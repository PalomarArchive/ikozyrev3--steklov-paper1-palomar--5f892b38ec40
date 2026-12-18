module

public import SteklovLean.HalfSpaceGreenMultiplier
public import SteklovLean.LocalWeakSecondCutoff

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Function
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceGreenCompactCutoff
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier
local notation "ν" => volume.restrict upperHalfPlane

variable {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
  {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- The existing exact Green multiplier with all L-infinity premises
discharged by smooth compact support. The output keeps literal product
traces, including the derivative-of-cutoff value-trace term. -/
def of_compact (Q : UpperGreenW22Data f J H)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    UpperGreenW22Data (mulValue a f) (mulFirst a f J) (mulSecond a f J H) := by
  have hd (i : Fin 2) := EuclideanClosable.contDiff_fderiv_apply ha (coordinateAxis i)
  have hdc (i : Fin 2) := hc.fderiv_apply ℝ (coordinateAxis i)
  apply UpperGreenW22Data.mulSmoothOfMemLpTop Q ha
  · exact (ha.continuous.memLp_top_of_hasCompactSupport hc volume).restrict upperHalfPlane
  · intro i
    exact ((hd i).continuous.memLp_top_of_hasCompactSupport (hdc i) volume).restrict upperHalfPlane
  · intro i j
    exact ((EuclideanClosable.contDiff_fderiv_apply (hd i) (coordinateAxis j)).continuous.memLp_top_of_hasCompactSupport
      ((hdc i).fderiv_apply ℝ (coordinateAxis j)) volume).restrict upperHalfPlane
  · exact memLp_boundary ha.continuous.continuousOn hc ⊤
  · intro i
    exact memLp_boundary (hd i).continuous.continuousOn (hdc i) ⊤

/-- The value trace is exactly the old trace multiplied by the cutoff. -/
theorem value_trace (Q : UpperGreenW22Data f J H)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (t : ℝ) :
    (of_compact Q a ha hc).valueTrace t = a (boundaryPoint t) * Q.valueTrace t := rfl

/-- The first trace retains both terms in the product rule. -/
theorem first_trace (Q : UpperGreenW22Data f J H)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (i : Fin 2) (t : ℝ) :
    (of_compact Q a ha hc).firstTrace i t =
      a (boundaryPoint t) * Q.firstTrace i t +
        fderiv ℝ a (boundaryPoint t) (coordinateAxis i) * Q.valueTrace t := rfl

/-- Every slot of the full product jet is supported in the cutoff. -/
theorem support (a f : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ)
    (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
    tsupport (mulValue a f) ⊆ tsupport a ∧
    (∀ i, tsupport (mulFirst a f J i) ⊆ tsupport a) ∧
    ∀ i j, tsupport (mulSecond a f J H i j) ⊆ tsupport a := by
  refine ⟨tsupport_mul_subset_left, ?_, ?_⟩
  · intro i
    have he : mulFirst a f J i = LocalWeakSecondCutoff.first a f (J i) (coordinateAxis i) := by
      funext x
      dsimp only [mulFirst, LocalWeakSecondCutoff.first]
      ring
    rw [he]
    exact LocalWeakSecondCutoff.tsupport_first a f (J i) (coordinateAxis i)
  · intro i j
    have he : mulSecond a f J H i j =
        LocalWeakSecondCutoff.second a f (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j) := by
      funext x
      dsimp only [mulSecond, LocalWeakSecondCutoff.second]
      ring
    rw [he]
    exact LocalWeakSecondCutoff.tsupport_second a f (J i) (J j) (H i j) (coordinateAxis i) (coordinateAxis j)

/-- Local physical trace identities give global identities for an inner
cutoff supported in that region. The conormal includes the full correction
from differentiating the cutoff; it is not simply the cutoff times the load. -/
theorem traces (Q : UpperGreenW22Data f J H)
    (a : CoordinatePlane → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {U : Set CoordinatePlane} (hs : tsupport a ⊆ U)
    (u R : ℝ → ℝ) (b : Fin 2 → ℝ → ℝ)
    (hvalue : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U → Q.valueTrace t = u t)
    (hconormal : ∀ᵐ t ∂(volume : Measure ℝ), boundaryPoint t ∈ U →
      -(∑ j, b j t * Q.firstTrace j t) = R t) :
    ((of_compact Q a ha hc).valueTrace =ᵐ[volume] fun t ↦ a (boundaryPoint t) * u t) ∧
    ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, b j t * (of_compact Q a ha hc).firstTrace j t) =
        a (boundaryPoint t) * R t -
          (∑ j, b j t * fderiv ℝ a (boundaryPoint t) (coordinateAxis j)) * u t := by
  constructor
  · filter_upwards [hvalue] with t ht
    rw [value_trace]
    by_cases htU : boundaryPoint t ∈ U
    · rw [ht htU]
    · rw [image_eq_zero_of_notMem_tsupport (fun hx ↦ htU (hs hx)), zero_mul, zero_mul]
  · filter_upwards [hvalue, hconormal] with t hv hn
    have he : -(∑ j, b j t * (of_compact Q a ha hc).firstTrace j t) =
        a (boundaryPoint t) * (-(∑ j, b j t * Q.firstTrace j t)) -
          (∑ j, b j t * fderiv ℝ a (boundaryPoint t) (coordinateAxis j)) * Q.valueTrace t := by
      simp only [first_trace, Fin.sum_univ_two]
      ring
    rw [he]
    by_cases htU : boundaryPoint t ∈ U
    · rw [hv htU, hn htU]
    · have hs0 : boundaryPoint t ∉ tsupport a := fun hx ↦ htU (hs hx)
      have hd (j : Fin 2) : fderiv ℝ a (boundaryPoint t) (coordinateAxis j) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x ↦ fderiv ℝ a x (coordinateAxis j))
          (fun hx ↦ hs0 ((tsupport_fderiv_apply_subset ℝ (coordinateAxis j)) hx))
      simp only [image_eq_zero_of_notMem_tsupport hs0, hd, zero_mul, mul_zero,
        Finset.sum_const_zero, sub_zero]

end SteklovLean.HalfSpaceGreenCompactCutoff

/-- info: 'SteklovLean.HalfSpaceGreenCompactCutoff.of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenCompactCutoff.of_compact

/-- info: 'SteklovLean.HalfSpaceGreenCompactCutoff.value_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenCompactCutoff.value_trace

/-- info: 'SteklovLean.HalfSpaceGreenCompactCutoff.first_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenCompactCutoff.first_trace

/-- info: 'SteklovLean.HalfSpaceGreenCompactCutoff.support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenCompactCutoff.support

/-- info: 'SteklovLean.HalfSpaceGreenCompactCutoff.traces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceGreenCompactCutoff.traces
