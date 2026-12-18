module

public import SteklovLean.CompatibleInteriorTargetWeak

@[expose] public section

/-!
# Measurable intrinsic field readings in every full physical chart

Measurable scalar coefficients on a full countable chart cover give measurable
readings in any new chart. The proof uses the actual tangent-bundle transition,
finite basis reconstruction and countable measure gluing on physical overlaps.
No boundary null-set or target measurability assumption is needed.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.ChartFieldMeasurability

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open WeakDeriv ClosableManifold ChartLocalH2 WeakCotangentTransition
open WeakCorrectedHessianTransition CovariantHessianTransition
open WeakCotangentGluing WeakCorrectedHessianGluing InducedCorrectedHessianBundle
open InducedLeviChristoffelTransition InvariantWeakCoefficientBounds


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (b : Module.Basis (Fin 2) ℝ E)
  (C : BoundaryInteriorAtlas.CountableChartCover (M := M) I)
  (ν : Measure M)


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
set_option backward.isDefEq.respectTransparency false in
private theorem covector_frame_sum (s c p : M)
    (hs : p ∈ (extChartAt I s).source) (hc : p ∈ (extChartAt I c).source)
    (G : TangentSpace I p →L[ℝ] ℝ) (v : E) :
    G (chartFrameFib I c p v) = ∑ i, b.coord i (tangentCoordChange I c s p v) *
      G (chartFrameFib I s p (b i)) := by
  change G (chartFrame I c p v) = _
  rw [chartFrame_comp I hs hc, ContinuousLinearMap.comp_apply]
  let L : E →ₗ[ℝ] ℝ := G.toLinearMap.comp (chartFrame I s p).toLinearMap
  have he := congrArg L (b.sum_repr (tangentCoordChange I c s p v)).symm
  simp only [map_sum, map_smul, smul_eq_mul] at he
  exact he

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
set_option backward.isDefEq.respectTransparency false in
private theorem bilinear_frame_sum (s c p : M)
    (hs : p ∈ (extChartAt I s).source) (hc : p ∈ (extChartAt I c).source)
    (Q : TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) (v w : E) :
    Q (chartFrameFib I c p v) (chartFrameFib I c p w) =
      ∑ i, ∑ j, (b.coord i (tangentCoordChange I c s p v) *
        b.coord j (tangentCoordChange I c s p w)) *
        Q (chartFrameFib I s p (b i)) (chartFrameFib I s p (b j)) := by
  have he : Q (chartFrameFib I c p v) =
      ∑ i, b.coord i (tangentCoordChange I c s p v) • Q (chartFrameFib I s p (b i)) := by
    change Q (chartFrame I c p v) = _
    rw [chartFrame_comp I hs hc, ContinuousLinearMap.comp_apply]
    let L : E →ₗ[ℝ] TangentSpace I p →L[ℝ] ℝ :=
      Q.toLinearMap.comp (chartFrame I s p).toLinearMap
    have he := congrArg L (b.sum_repr (tangentCoordChange I c s p v)).symm
    simp only [map_sum, map_smul] at he
    exact he
  rw [he]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [covector_frame_sum I b s c p hs hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
private theorem transition_coord_measurable (s c : M) (v : E) (i : Fin 2) :
    AEStronglyMeasurable (fun p ↦ b.coord i (tangentCoordChange I c s p v))
      (ν.restrict ((extChartAt I c).source ∩ (extChartAt I s).source)) := by
  have hsc : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  have hss : MeasurableSet (extChartAt I s).source := by
    simpa only [extChartAt_source] using (chartAt H s).open_source.measurableSet
  apply ContinuousOn.aestronglyMeasurable _ (hsc.inter hss)
  exact (LinearMap.toContinuousLinearMap (b.coord i)).continuous.comp_continuousOn
    ((continuousOn_tangentCoordChange (I := I) c s).clm_apply continuousOn_const)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
private theorem cover_intersections (c : M) :
    (extChartAt I c).source = ⋃ n : ℕ,
      (extChartAt I c).source ∩ (extChartAt I (C.centres n)).source := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨n, hn⟩ := C.cover p
    exact mem_iUnion.mpr ⟨n, hp, hn⟩
  · exact iUnion_subset fun _ ↦ inter_subset_left

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Measurable covector readings on the original full cover give
measurable readings in any new full physical chart, for the same measure. -/
theorem covector_on_full_chart
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ n i, AEStronglyMeasurable
      (fun p ↦ G p (chartFrameFib I (C.centres n) p (b i)))
      (ν.restrict ((extChartAt I (C.centres n)).source))) (c : M) (v : E) :
    AEStronglyMeasurable (fun p ↦ G p (chartFrameFib I c p v))
      (ν.restrict ((extChartAt I c).source)) := by
  rw [cover_intersections I C c]
  apply AEStronglyMeasurable.iUnion
  intro n
  have hν : ν.restrict ((extChartAt I c).source ∩ (extChartAt I (C.centres n)).source) ≤
      ν.restrict (extChartAt I (C.centres n)).source :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hg (i : Fin 2) := (hG n i).mono_measure hν
  have ht (i : Fin 2) := transition_coord_measurable I b ν (C.centres n) c v i
  apply (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦ (ht i).mul (hg i))).congr
  have hsc : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  filter_upwards [ae_restrict_mem (hsc.inter ((C.fullAtlas I).patch_measurable n))] with p hp
  exact (covector_frame_sum I b (C.centres n) c p hp.2 hp.1 (G p) v).symm

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] [T2Space M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Measurable corrected tensor coefficients on the original full cover
give measurable evaluations on two vectors of every new full physical frame. -/
theorem covariant2_on_full_chart
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hQ : ∀ n i j, AEStronglyMeasurable
      (fun p ↦ Q p (chartFrameFib I (C.centres n) p (b i))
        (chartFrameFib I (C.centres n) p (b j)))
      (ν.restrict ((extChartAt I (C.centres n)).source))) (c : M) (v w : E) :
    AEStronglyMeasurable (fun p ↦ Q p (chartFrameFib I c p v) (chartFrameFib I c p w))
      (ν.restrict ((extChartAt I c).source)) := by
  rw [cover_intersections I C c]
  apply AEStronglyMeasurable.iUnion
  intro n
  have hν : ν.restrict ((extChartAt I c).source ∩ (extChartAt I (C.centres n)).source) ≤
      ν.restrict (extChartAt I (C.centres n)).source :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hq (i j : Fin 2) := (hQ n i j).mono_measure hν
  have ht (i : Fin 2) := transition_coord_measurable I b ν (C.centres n) c v i
  have ht' (j : Fin 2) := transition_coord_measurable I b ν (C.centres n) c w j
  apply (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ ↦
      ((ht i).mul (ht' j)).mul (hq i j)))).congr
  have hsc : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  filter_upwards [ae_restrict_mem (hsc.inter ((C.fullAtlas I).patch_measurable n))] with p hp
  exact (bilinear_frame_sum I b (C.centres n) c p hp.2 hp.1 (Q p) v w).symm

/-- Measurable original field coefficients on arbitrary covering weak patches
suffice on every full target chart. Full source charts are not required. -/
theorem covector_on_chart_of_patches
    (A : WeakW22Atlas (M := M) I)
    (G : ∀ p : M, TangentSpace I p →L[ℝ] ℝ)
    (hG : ∀ n i, AEStronglyMeasurable
      (fun p ↦ G p (chartFrameFib I (A.centres n) p (b i)))
      (ν.restrict (A.patch n))) (c : M) (v : E) :
    AEStronglyMeasurable (fun p ↦ G p (chartFrameFib I c p v))
      (ν.restrict ((extChartAt I c).source)) := by
  have hcover : (extChartAt I c).source = ⋃ n : ℕ, (extChartAt I c).source ∩ A.patch n := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨n, hn⟩ := A.cover p
      exact mem_iUnion.mpr ⟨n, hp, hn⟩
    · exact iUnion_subset fun _ ↦ inter_subset_left
  rw [hcover]
  apply AEStronglyMeasurable.iUnion
  intro n
  have hν : ν.restrict ((extChartAt I c).source ∩ A.patch n) ≤
      ν.restrict (A.patch n) :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hg (i : Fin 2) := (hG n i).mono_measure hν
  have hsub : ν.restrict ((extChartAt I c).source ∩ A.patch n) ≤
      ν.restrict ((extChartAt I c).source ∩ (extChartAt I (A.centres n)).source) :=
    Measure.restrict_mono (inter_subset_inter_right _ (A.patch_subset_source n)) le_rfl
  have ht (i : Fin 2) := (transition_coord_measurable I b ν (A.centres n) c v i).mono_measure hsub
  apply (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦ (ht i).mul (hg i))).congr
  have hsc : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  filter_upwards [ae_restrict_mem (hsc.inter (A.patch_measurable n))] with p hp
  exact (covector_frame_sum I b (A.centres n) c p (A.patch_subset_source n hp.2) hp.1 (G p) v).symm

/-- Measurable original field coefficients on arbitrary covering weak patches
suffice on every full target chart. Full source charts are not required. -/
theorem covariant2_on_chart_of_patches
    (A : WeakW22Atlas (M := M) I)
    (Q : ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ)
    (hQ : ∀ n i j, AEStronglyMeasurable
      (fun p ↦ Q p (chartFrameFib I (A.centres n) p (b i))
        (chartFrameFib I (A.centres n) p (b j)))
      (ν.restrict (A.patch n))) (c : M) (v w : E) :
    AEStronglyMeasurable (fun p ↦ Q p (chartFrameFib I c p v) (chartFrameFib I c p w))
      (ν.restrict ((extChartAt I c).source)) := by
  have hcover : (extChartAt I c).source = ⋃ n : ℕ, (extChartAt I c).source ∩ A.patch n := by
    apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨n, hn⟩ := A.cover p
      exact mem_iUnion.mpr ⟨n, hp, hn⟩
    · exact iUnion_subset fun _ ↦ inter_subset_left
  rw [hcover]
  apply AEStronglyMeasurable.iUnion
  intro n
  have hν : ν.restrict ((extChartAt I c).source ∩ A.patch n) ≤
      ν.restrict (A.patch n) :=
    Measure.restrict_mono inter_subset_right le_rfl
  have hq (i j : Fin 2) := (hQ n i j).mono_measure hν
  have hsub : ν.restrict ((extChartAt I c).source ∩ A.patch n) ≤
      ν.restrict ((extChartAt I c).source ∩ (extChartAt I (A.centres n)).source) :=
    Measure.restrict_mono (inter_subset_inter_right _ (A.patch_subset_source n)) le_rfl
  have ht (i : Fin 2) := (transition_coord_measurable I b ν (A.centres n) c v i).mono_measure hsub
  have ht' (j : Fin 2) := (transition_coord_measurable I b ν (A.centres n) c w j).mono_measure hsub
  apply (Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun j _ ↦
      ((ht i).mul (ht' j)).mul (hq i j)))).congr
  have hsc : MeasurableSet (extChartAt I c).source := by
    simpa only [extChartAt_source] using (chartAt H c).open_source.measurableSet
  filter_upwards [ae_restrict_mem (hsc.inter (A.patch_measurable n))] with p hp
  exact (bilinear_frame_sum I b (A.centres n) c p (A.patch_subset_source n hp.2) hp.1 (Q p) v w).symm

/-- The original weighted weak carrier supplies canonical field measurability
on every full chart, even when its source patches are proper compact subsets. -/
theorem full_readings_of_data (μ : Measure E) [μ.IsAddHaarMeasure]
    (rho : M → ℝ) (δ : ℝ) (hE : Module.finrank ℝ E = 2)
    (A : WeakW22Atlas (M := M) I) (u : WeakW22Raw I A)
    (hu : InvariantWeakW22Data I μ b rho δ hE A u) (c : M) :
    (∀ i, AEStronglyMeasurable (fun p ↦ u.gradient p (chartFrameFib I c p (b i)))
      ((MS.mu1 I μ b rho δ).restrict (extChartAt I c).source)) ∧
    (∀ i j, AEStronglyMeasurable
      (fun p ↦ u.hessian p (chartFrameFib I c p (b i)) (chartFrameFib I c p (b j)))
      ((MS.mu2 I μ b rho δ).restrict (extChartAt I c).source)) := by
  constructor
  · intro i
    apply covector_on_chart_of_patches I b (MS.mu1 I μ b rho δ) A u.gradient
    intro n k
    exact (hu.gradient_coeff_measurable n k).congr
      (gradientCoeff_eq_ae_frame_reading I μ b hu n k)
  · intro i j
    apply covariant2_on_chart_of_patches I b (MS.mu2 I μ b rho δ) A u.hessian
    intro n k l
    apply (hu.hessian_coeff_measurable n k l).congr
    filter_upwards [hu.hessian_chart_reading n, ae_restrict_mem (A.patch_measurable n)] with p hp hpatch
    rw [hp]
    have hs := A.patch_subset_source n hpatch
    have he := IntrinsicChartNorm.localCovariant2Field_frame_reading I b hs (u.hessianCoeff n) k l
    simp only [← chartFrameFib_basis_eq_frame I b (A.centres n) p hs] at he
    exact he.symm

end SteklovLean.ChartFieldMeasurability

/-- info: 'SteklovLean.ChartFieldMeasurability.covector_on_full_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartFieldMeasurability.covector_on_full_chart

/-- info: 'SteklovLean.ChartFieldMeasurability.covariant2_on_full_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartFieldMeasurability.covariant2_on_full_chart

/-- info: 'SteklovLean.ChartFieldMeasurability.covector_on_chart_of_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartFieldMeasurability.covector_on_chart_of_patches

/-- info: 'SteklovLean.ChartFieldMeasurability.covariant2_on_chart_of_patches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartFieldMeasurability.covariant2_on_chart_of_patches

/-- info: 'SteklovLean.ChartFieldMeasurability.full_readings_of_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ChartFieldMeasurability.full_readings_of_data
