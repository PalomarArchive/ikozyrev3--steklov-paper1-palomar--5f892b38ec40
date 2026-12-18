module

public import SteklovLean.HalfSpaceEnergyIntegration

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BigOperators
namespace SteklovLean.HalfSpaceLocalEnergyBound
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- On a measurable region where the cutoff is one, a scalar difference has
its unweighted local energy bounded by its weighted global energy.  This is
the componentwise form needed when separate PDE estimates provide different
step ranges and constants for the members of a finite derivative layer. -/
theorem component_single
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : CoordinatePlane → ℝ)
    (hJ : MemLp J 2 ν) {V : Set CoordinatePlane}
    (hV : MeasurableSet V) (hone : ∀ x ∈ V, η x = 1) (a : ℝ) :
    MemLp (difference J a) 2 ((ν).restrict V) ∧
    (∫ x in V, (difference J a x)^2 ∂ν) ≤
      (∫ x, (η x)^2 * (difference J a x)^2 ∂ν) := by
  have hi := (memLp hJ a).restrict V
  have hηL : MemLp η ⊤ ν :=
    hη.continuous.memLp_top_of_hasCompactSupport hc ν
  have hP : Integrable
      (fun x ↦ (η x)^2 * (difference J a x)^2) ν := by
    have hm := ((memLp hJ a).mul' (r := 2) hηL).integrable_sq
    apply hm.congr
    filter_upwards with x
    ring
  refine ⟨hi, (integral_mono_ae hi.integrable_sq hP.integrableOn ?_).trans
    (setIntegral_le_integral hP (Eventually.of_forall (fun x ↦ by positivity)))⟩
  filter_upwards [ae_restrict_mem hV] with x hx
  rw [hone x hx, one_pow, one_mul]

/-- Finite-family version of the component extraction estimate.  This is
the form used by an arbitrary symmetric derivative layer, whose index type
is `Fin (m+1)` rather than the fixed coordinate type `Fin 2`. -/
theorem component_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : ι → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) {V : Set CoordinatePlane}
    (hV : MeasurableSet V) (hone : ∀ x ∈ V, η x = 1)
    (a : ℝ) (i : ι) :
    MemLp (difference (J i) a) 2 ((ν).restrict V) ∧
    (∫ x in V, (difference (J i) a x)^2 ∂ν) ≤
      (∫ x, (η x)^2 * ∑ j : ι, (difference (J j) a x)^2 ∂ν) := by
  have hi := (memLp (hJ i) a).restrict V
  have hηL : MemLp η ⊤ ν :=
    hη.continuous.memLp_top_of_hasCompactSupport hc ν
  have hp (j : ι) : Integrable
      (fun x ↦ (η x)^2 * (difference (J j) a x)^2) ν := by
    have hm := ((memLp (hJ j) a).mul' (r := 2) hηL).integrable_sq
    apply hm.congr
    filter_upwards with x
    ring
  have hP : Integrable
      (fun x ↦ (η x)^2 * ∑ j : ι, (difference (J j) a x)^2) ν := by
    have hs := integrable_finsetSum Finset.univ (fun j _ ↦ hp j)
    apply hs.congr
    filter_upwards with x
    rw [Finset.mul_sum]
  refine ⟨hi, (integral_mono_ae hi.integrable_sq hP.integrableOn ?_).trans
    (setIntegral_le_integral hP (Eventually.of_forall (fun x ↦ by positivity)))⟩
  filter_upwards [ae_restrict_mem hV] with x hx
  rw [hone x hx, one_pow, one_mul]
  exact Finset.single_le_sum
    (fun j _ ↦ sq_nonneg (difference (J j) a x)) (Finset.mem_univ i)

/-- On a measurable region where the energy cutoff is one, each actual
component difference has an unweighted L2 bound by the whole weighted energy. -/
theorem component (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) {V : Set CoordinatePlane} (hV : MeasurableSet V)
    (hone : ∀ x ∈ V, η x = 1) (a : ℝ) (i : Fin 2) :
    MemLp (difference (J i) a) 2 ((ν).restrict V) ∧
    (∫ x in V, (difference (J i) a x)^2 ∂ν) ≤
      (∫ x, (η x)^2 * ∑ j : Fin 2, (difference (J j) a x)^2 ∂ν) := by
  have hi := (memLp (hJ i) a).restrict V
  have hP := (HalfSpaceEnergyIntegration.terms η hη hc J J (J 1) hJ hJ (hJ 1) a).1
  refine ⟨hi, (integral_mono_ae hi.integrable_sq hP.integrableOn ?_).trans
    (setIntegral_le_integral hP (Eventually.of_forall (fun x ↦ by positivity)))⟩
  filter_upwards [ae_restrict_mem hV] with x hx
  rw [hone x hx, one_pow, one_mul]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (difference (J j) a x)) (Finset.mem_univ i)

/-- The closed-ball plateau radius is selected from the cutoff germ before
any field, step range, or energy bound is supplied.  Every later field obeying
the weighted estimate inherits its component estimates on this same ball. -/
theorem exists_neighborhood_before_data
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (z : CoordinatePlane)
    (hone : η =ᶠ[𝓝 z] fun _ ↦ 1) :
    ∃ r : ℝ, 0 < r ∧ (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∀ (J : Fin 2 → CoordinatePlane → ℝ)
        (hJ : ∀ i, MemLp (J i) 2 ν) (δ N : ℝ),
        (∀ a : ℝ, ‖boundaryPoint a‖ < δ →
          (∫ x, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2 ∂ν) ≤ N) →
        ∀ a : ℝ, ‖boundaryPoint a‖ < δ → ∀ i : Fin 2,
          MemLp (difference (J i) a) 2
            ((ν).restrict (Metric.closedBall z r)) ∧
          (∫ x in Metric.closedBall z r,
            (difference (J i) a x)^2 ∂ν) ≤ N := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hone
  have hclosed : ∀ x ∈ Metric.closedBall z (r / 2), η x = 1 := by
    intro x hx
    exact hball (lt_of_le_of_lt hx (by linarith))
  refine ⟨r / 2, by linarith, hclosed, ?_⟩
  intro J hJ δ N hb a ha i
  have hh := component η hη hc J hJ measurableSet_closedBall hclosed a i
  exact ⟨hh.1, hh.2.trans (hb a ha)⟩

/-- The cutoff plateau can be selected before an arbitrary finite family is
supplied; every component then inherits the common local difference bound. -/
theorem exists_neighborhood_before_data_finite
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (z : CoordinatePlane)
    (hone : η =ᶠ[𝓝 z] fun _ ↦ 1) :
    ∃ r : ℝ, 0 < r ∧ (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∀ (J : ι → CoordinatePlane → ℝ)
        (hJ : ∀ i, MemLp (J i) 2 ν) (δ N : ℝ),
        (∀ a : ℝ, ‖boundaryPoint a‖ < δ →
          (∫ x, (η x)^2 * ∑ i : ι, (difference (J i) a x)^2 ∂ν) ≤ N) →
        ∀ a : ℝ, ‖boundaryPoint a‖ < δ → ∀ i : ι,
          MemLp (difference (J i) a) 2
            ((ν).restrict (Metric.closedBall z r)) ∧
          (∫ x in Metric.closedBall z r,
            (difference (J i) a x)^2 ∂ν) ≤ N := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hone
  have hclosed : ∀ x ∈ Metric.closedBall z (r / 2), η x = 1 := by
    intro x hx
    exact hball (lt_of_le_of_lt hx (by linarith))
  refine ⟨r / 2, by linarith, hclosed, ?_⟩
  intro J hJ δ N hb a ha i
  have hh := component_finite η hη hc J hJ
    measurableSet_closedBall hclosed a i
  exact ⟨hh.1, hh.2.trans (hb a ha)⟩

/-- A cutoff germ equal to one gives a positive closed-ball neighborhood with
uniform unweighted bounds for both components and every allowed step. -/
theorem neighborhood (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (z : CoordinatePlane)
    (hone : η =ᶠ[𝓝 z] fun _ ↦ 1) (δ N : ℝ)
    (hb : ∀ a : ℝ, ‖boundaryPoint a‖ < δ →
      (∫ x, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2 ∂ν) ≤ N) :
    ∃ r : ℝ, 0 < r ∧ (∀ x ∈ Metric.closedBall z r, η x = 1) ∧
      ∀ a : ℝ, ‖boundaryPoint a‖ < δ → ∀ i : Fin 2,
        MemLp (difference (J i) a) 2 ((ν).restrict (Metric.closedBall z r)) ∧
        (∫ x in Metric.closedBall z r, (difference (J i) a x)^2 ∂ν) ≤ N := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hone
  have hclosed : ∀ x ∈ Metric.closedBall z (r/2), η x = 1 := by
    intro x hx
    exact hball (lt_of_le_of_lt hx (by linarith))
  refine ⟨r/2, by linarith, hclosed, ?_⟩
  intro a ha i
  have hh := component η hη hc J hJ measurableSet_closedBall hclosed a i
  exact ⟨hh.1, hh.2.trans (hb a ha)⟩

end SteklovLean.HalfSpaceLocalEnergyBound

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.component_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.component_single

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.component

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.component_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.component_finite

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.exists_neighborhood_before_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.exists_neighborhood_before_data

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.exists_neighborhood_before_data_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.exists_neighborhood_before_data_finite

/-- info: 'SteklovLean.HalfSpaceLocalEnergyBound.neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceLocalEnergyBound.neighborhood
