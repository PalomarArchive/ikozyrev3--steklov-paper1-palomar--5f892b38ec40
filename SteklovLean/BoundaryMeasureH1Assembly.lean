module

public import SteklovLean.FullChartBoundaryNormalizedCoefficient
public import SteklovLean.BoundaryCompactWeakH1
public import SteklovLean.BoundaryMeasureSobolevSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology BigOperators ENNReal
namespace SteklovLean.BoundaryMeasureH1Assembly
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartBoundaryPartition
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLocalizationSystem FullChartBoundaryNormalizedCoefficient
open FullChartGlobalBoundaryMeasure (coreBoundary coreBoundary_subset_source)
open BoundaryMeasureSobolevSpace
open BoundaryCircle BoundaryRealL2 BoundaryLinePeriodization FiniteCircleSobolevSynthesis
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (ν : Measure M)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A cutoff which is one on the physical core disappears under the true
partition weight. This is a pointwise identity in the original parameter. -/
theorem weight_mul_cutoff {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    (a : Fin r → CoordinatePlane → ℝ)
    (hcore : ∀ i q, q ∈ (P i).core →
      a i ((centeredChart e C (P i)) (extChartAt I (C.centres (P i).chartIndex) q)) = 1)
    (i : Fin r) (t : ℝ) :
    weight e C P Q i t * a i (boundaryPoint t) = weight e C P Q i t := by
  by_cases ht : t ∈ tsupport (weight e C P Q i)
  · obtain ⟨q, hq, rfl⟩ := support_weight e C P Q i ht
    have hx := linePoint_tangential_coordinate e (P i).modelPoint
      (extChartAt I (C.centres (P i).chartIndex) q) (P i).modelPoint_mem_frontier
      (coordinates_mem_model_boundary e (C.centres (P i).chartIndex)
        (coreBoundary_subset_source e C (P i) hq) hq.2)
    change linePoint e (P i).modelPoint
      (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) q) = _ at hx
    rw [linePoint_eq_inverse_affine] at hx
    have he := congrArg (centeredChart e C (P i)) hx
    change (centeredChart e C (P i)) ((centeredChart e C (P i)).symm
      (boundaryPoint (boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) q))) = _ at he
    rw [(centeredChart e C (P i)).apply_symm_apply] at he
    rw [he, hcore i q hq.1, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]

/-- A finite family of genuine line weak pairs reconstructs a physical H¹
field as soon as multiplication by the partition weights identifies their
values with the localized physical representative.  Agreement is required
only after weighting, which is the natural interface for overlapping weak
trace representatives. -/
theorem exists_bound_of_local_pairs {r : ℕ}
    (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (L : Localization e C ν P Q scale) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : Lp ℝ 2 ν)
      (u d : Fin r → ℝ → ℝ),
      (∀ i, MemLp (u i) 2 volume) →
      (∀ i, MemLp (d i) 2 volume) →
      (∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2
        volume (u i) (d i) 1 univ) →
      (∀ i,
        (fun t ↦ weight e C P Q i t * u i t) =ᵐ[volume]
          fun t ↦ weight e C P Q i t *
            (τ : M → ℝ) (physicalPoint e (P i).modelPoint
              (C.centres (P i).chartIndex) t)) →
      ∃ v : L.Space (by norm_num : (0 : ℝ) ≤ 1),
        L.physical (by norm_num) v = τ ∧
        ‖v‖^2 ≤ B * (‖τ‖^2 +
          ∑ i, ((∫ t, (u i t)^2) + ∫ t, (d i t)^2)) := by
  classical
  have hwindow (i : Fin r) : tsupport (weight e C P Q i) ⊆
      Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have H := abs_lt.mp (L.support_margin i t (support_weight e C P Q i ht))
    have hs := mul_pos L.positive_scale Real.pi_pos
    constructor <;> nlinarith [H.1, H.2]
  choose B hB hlocal using fun i ↦ BoundaryCompactWeakH1.exists_bound
    (weight e C P Q i) (smooth_weight e C P Q i)
      (compact_weight e C P Q i) L.positive_scale (hwindow i)
  refine ⟨1 + ∑ i, B i, add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ ↦ hB i), ?_⟩
  intro τ u d hu hd hweak hread
  choose f hf hdf hbound using fun i ↦
    hlocal i (u i) (d i) (hu i) (hd i) (hweak i)
  have hcircle (i : Fin r) :
      circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (f i) =
        L.localize τ i := by
    apply Lp.ext
    have hp := (BoundaryLinePeriodization.parameter_quasiMeasurePreserving
      L.positive_scale).ae_eq_comp (hread i)
    filter_upwards [hf i, hp, L.reading i τ τ (.rfl)]
      with θ hθ hpθ hLθ
    exact hθ.trans (hpθ.trans hLθ.symm)
  obtain ⟨v, hv⟩ := (L.mem_range_physical
    (by norm_num : (0 : ℝ) ≤ 1) τ).mpr (fun i ↦ ⟨f i, hcircle i⟩)
  have hdata (i : Fin r) :
      L.localData (by norm_num : (0 : ℝ) ≤ 1) v i = f i := by
    apply circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1)
    have he := congrArg (fun z : Fin r → CircleL2 ↦ z i)
      (L.synthesis_localData (by norm_num) v)
    simpa only [synthesis_apply, hv, hcircle] using he
  let S := ‖τ‖^2 +
    ∑ i, ((∫ t, (u i t)^2) + ∫ t, (d i t)^2)
  have hτS : ‖τ‖^2 ≤ S := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ add_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  have hiS (i : Fin r) :
      (∫ t, (u i t)^2) + ∫ t, (d i t)^2 ≤ S := by
    calc
      _ ≤ ∑ j : Fin r,
          ((∫ t, (u j t)^2) + ∫ t, (d j t)^2) :=
        Finset.single_le_sum (fun j _ ↦ add_nonneg
          (integral_nonneg fun _ ↦ sq_nonneg (u j _))
          (integral_nonneg fun _ ↦ sq_nonneg (d j _)))
            (Finset.mem_univ i)
      _ ≤ S := by dsimp only [S]; nlinarith only [sq_nonneg ‖τ‖]
  have hsize (i : Fin r) : ‖f i‖^2 ≤ B i * S :=
    (hbound i).trans (mul_le_mul_of_nonneg_left (hiS i) (hB i))
  refine ⟨v, hv, ?_⟩
  rw [L.norm_sq (by norm_num : (0 : ℝ) ≤ 1), hv]
  simp_rw [hdata]
  calc
    _ ≤ S + ∑ i, B i * S :=
      add_le_add hτS (Finset.sum_le_sum fun i _ ↦ hsize i)
    _ = (1 + ∑ i, B i) * S := by rw [← Finset.sum_mul]; ring

/-- The actual finite localization reconstructs full physical H1 from the
cutoff weak pairs, with a single geometric constant before all fields. -/
theorem exists_bound {r : ℕ} (P : Fin r → Patch I C) (Q : Partition I C P)
    {scale : ℝ} (L : Localization e C ν P Q scale)
    (a : Fin r → CoordinatePlane → ℝ)
    (hcore : ∀ i q, q ∈ (P i).core →
      a i ((centeredChart e C (P i)) (extChartAt I (C.centres (P i).chartIndex) q)) = 1)
    (A : Fin r → ℝ) (hA : ∀ i, 0 ≤ A i)
    (hvalue : ∀ i (τ : Lp ℝ 2 ν),
      let v := fun t ↦ a i (boundaryPoint t) *
        (τ : M → ℝ) (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)
      MemLp v 2 volume ∧ (∫ t, (v t)^2) ≤ A i * ‖τ‖^2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ : Lp ℝ 2 ν) (d : Fin r → ℝ → ℝ),
      (∀ i, MemLp (d i) 2 volume) →
      (∀ i, WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (fun t ↦ a i (boundaryPoint t) *
          (τ : M → ℝ) (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t))
        (d i) 1 univ) →
      ∃ u : L.Space (by norm_num : (0 : ℝ) ≤ 1),
        L.physical (by norm_num) u = τ ∧
        ‖u‖^2 ≤ B * (‖τ‖^2 + ∑ i, ∫ t, (d i t)^2) := by
  classical
  have hwindow (i : Fin r) : tsupport (weight e C P Q i) ⊆
      Ioc (-scale * Real.pi) (scale * Real.pi) := by
    intro t ht
    have H := abs_lt.mp (L.support_margin i t (support_weight e C P Q i ht))
    have hs := mul_pos L.positive_scale Real.pi_pos
    constructor <;> nlinarith [H.1, H.2]
  choose B hB hlocal using fun i ↦ BoundaryCompactWeakH1.exists_bound
    (weight e C P Q i) (smooth_weight e C P Q i) (compact_weight e C P Q i)
    L.positive_scale (hwindow i)
  refine ⟨1 + ∑ i, B i * (A i + 1),
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hB i) (add_nonneg (hA i) zero_le_one)), ?_⟩
  intro τ d hd hweak
  let v (i : Fin r) := fun t ↦ a i (boundaryPoint t) *
    (τ : M → ℝ) (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)
  have hv (i : Fin r) := hvalue i τ
  choose f hf hdread hbound using fun i ↦ hlocal i (v i) (d i) (hv i).1 (hd i) (hweak i)
  have hread (i : Fin r) : circleSynthesis (by norm_num : (0 : ℝ) ≤ 1) (f i) = L.localize τ i := by
    apply Lp.ext
    filter_upwards [hf i, L.reading i τ τ (.rfl)] with θ hθ hLθ
    rw [hθ, hLθ]
    dsimp only [v]
    rw [← mul_assoc, weight_mul_cutoff e C P Q a hcore i]
  obtain ⟨u, hu⟩ := (L.mem_range_physical (by norm_num : (0 : ℝ) ≤ 1) τ).mpr
    (fun i ↦ ⟨f i, hread i⟩)
  have hdata (i : Fin r) : L.localData (by norm_num : (0 : ℝ) ≤ 1) u i = f i := by
    apply circleSynthesis_injective (by norm_num : (0 : ℝ) ≤ 1)
    have he := congrArg (fun z : Fin r → CircleL2 ↦ z i) (L.synthesis_localData (by norm_num) u)
    simpa only [synthesis_apply, hu, hread] using he
  let S := ‖τ‖^2 + ∑ i, ∫ t, (d i t)^2
  have hτS : ‖τ‖^2 ≤ S := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hdS (i : Fin r) : (∫ t, (d i t)^2) ≤ S := by
    calc
      _ ≤ ∑ j : Fin r, ∫ t, (d j t)^2 :=
        Finset.single_le_sum (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg (d j _))
          (Finset.mem_univ i)
      _ ≤ S := by dsimp only [S]; nlinarith only [sq_nonneg ‖τ‖]
  have hsize (i : Fin r) : ‖f i‖^2 ≤ B i * (A i + 1) * S := by
    calc
      _ ≤ B i * ((∫ t, (v i t)^2) + ∫ t, (d i t)^2) := hbound i
      _ ≤ B i * (A i * ‖τ‖^2 + ∫ t, (d i t)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hv i).2 le_rfl) (hB i)
      _ ≤ B i * (A i * S + S) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hτS (hA i)) (hdS i)) (hB i)
      _ = _ := by ring
  refine ⟨u, hu, ?_⟩
  rw [L.norm_sq (by norm_num : (0 : ℝ) ≤ 1), hu]
  simp_rw [hdata]
  calc
    _ ≤ S + ∑ i, B i * (A i + 1) * S :=
      add_le_add hτS (Finset.sum_le_sum fun i _ ↦ hsize i)
    _ = (1 + ∑ i, B i * (A i + 1)) * S := by rw [← Finset.sum_mul]; ring

end SteklovLean.BoundaryMeasureH1Assembly

/-- info: 'SteklovLean.BoundaryMeasureH1Assembly.weight_mul_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureH1Assembly.weight_mul_cutoff

/-- info: 'SteklovLean.BoundaryMeasureH1Assembly.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureH1Assembly.exists_bound

/-- info: 'SteklovLean.BoundaryMeasureH1Assembly.exists_bound_of_local_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMeasureH1Assembly.exists_bound_of_local_pairs
