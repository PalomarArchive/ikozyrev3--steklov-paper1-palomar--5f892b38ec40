module

public import SteklovLean.PlanarFluxReflectionGlue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace SteklovLean.PlanarFluxOneSided
open PlanarFluxReflection PlanarFluxReflectionGlue

def positive : Set Plane := {z | 0 ≤ z.1}
def negative : Set Plane := {z | z.1 ≤ 0}

/-- The reflected derivative needs the original derivative only within the
positive half-plane; the chain rule uses the actual map of half-planes. -/
theorem reflected_within (k : ℝ) (hk : 0 ≤ k) {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hV : HasFDerivWithinAt V D positive (reflect k z)) :
    HasFDerivWithinAt (reflected k V) (transformed k D) negative z := by
  have hm : MapsTo (reflect k) negative positive := by
    intro y hy
    change 0 ≤ -k * y.1
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk) hy
  exact (piola k).hasFDerivAt.comp_hasFDerivWithinAt z
    (hV.comp z (reflect k).hasFDerivAt.hasFDerivWithinAt hm)

/-- The negative branch matches the positive one-sided first jet at the
interface, without an ordinary derivative of the original flux there. -/
theorem extension_within_boundary {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hz : z.1 = 0) (hV : HasFDerivWithinAt V D positive z) :
    HasFDerivWithinAt (extension V) D negative z := by
  have hr (k : ℝ) : reflect k z = z := by ext <;> simp [reflect, hz]
  have h1 := reflected_within 1 (by norm_num) (V := V) (z := z) (D := D)
    (by simpa only [hr] using hV)
  have h2 := reflected_within 2 (by norm_num) (V := V) (z := z) (D := D)
    (by simpa only [hr] using hV)
  have h3 := reflected_within 3 (by norm_num) (V := V) (z := z) (D := D)
    (by simpa only [hr] using hV)
  have ht := ((h1.const_smul (6 : ℝ)).sub (h2.const_smul (8 : ℝ))).add (h3.const_smul (3 : ℝ))
  change HasFDerivWithinAt (extension V)
    ((6 : ℝ) • transformed 1 D - (8 : ℝ) • transformed 2 D + (3 : ℝ) • transformed 3 D) negative z at ht
  rw [transformed_combination] at ht
  exact ht

/-- The actual glued flux has an ordinary full derivative at the interface
from the original positive-sided derivative alone. -/
theorem glued_derivative_boundary {V : Plane → Plane} {z : Plane}
    {D : Plane →L[ℝ] Plane} (hz : z.1 = 0) (hV : HasFDerivWithinAt V D positive z) :
    HasFDerivAt (glued V) D z := by
  have hp : HasFDerivWithinAt (glued V) D positive z := hV.congr' (by
    intro y hy
    have hy' : 0 ≤ y.1 := hy
    simp [glued, hy']) (by simp [positive, hz])
  have hn : HasFDerivWithinAt (glued V) D negative z :=
    (extension_within_boundary hz hV).congr' (by
      intro y hy
      by_cases hpos : 0 ≤ y.1
      · have hy0 : y.1 = 0 := le_antisymm hy hpos
        simpa [glued, hpos] using (extension_eq_on_boundary V y hy0).symm
      · simp [glued, hpos]) (by simp [negative, hz])
  have hcover : positive ∪ negative = (univ : Set Plane) := by
    ext y
    simp only [positive, negative, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total 0 y.1
  have hu := hp.union hn
  rw [hcover] at hu
  exact hu.hasFDerivAt Filter.univ_mem

/-- A continuous one-sided first-derivative field produces a C1 extension
on the entire plane, with no assumptions on the original negative branch. -/
theorem contDiff_glued_of_jet {V : Plane → Plane} (D : Plane → Plane →L[ℝ] Plane)
    (hD : ContinuousOn D positive)
    (hV : ∀ z ∈ positive, HasFDerivWithinAt V (D z) positive z) :
    ContDiff ℝ 1 (glued V) := by
  have hm (k : ℝ) (hk : 0 ≤ k) : MapsTo (reflect k) negative positive := by
    intro y hy
    change 0 ≤ -k * y.1
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hk) hy
  let N : Plane → Plane →L[ℝ] Plane := fun z ↦
    (6 : ℝ) • transformed 1 (D (reflect 1 z)) -
      (8 : ℝ) • transformed 2 (D (reflect 2 z)) + (3 : ℝ) • transformed 3 (D (reflect 3 z))
  have hT (k : ℝ) (hk : 0 ≤ k) : ContinuousOn (fun z ↦ transformed k (D (reflect k z))) negative :=
    continuousOn_const.clm_comp
      ((hD.comp (reflect k).continuous.continuousOn (hm k hk)).clm_comp continuousOn_const)
  have hN : ContinuousOn N negative :=
    (((hT 1 (by norm_num)).const_smul (6 : ℝ)).sub
      ((hT 2 (by norm_num)).const_smul (8 : ℝ))).add ((hT 3 (by norm_num)).const_smul (3 : ℝ))
  have hext (z : Plane) (hz : z ∈ negative) : HasFDerivWithinAt (extension V) (N z) negative z := by
    have h (k : ℝ) (hk : 0 ≤ k) := reflected_within k hk (hV (reflect k z) (hm k hk hz))
    exact (((h 1 (by norm_num)).const_smul (6 : ℝ)).sub
      ((h 2 (by norm_num)).const_smul (8 : ℝ))).add ((h 3 (by norm_num)).const_smul (3 : ℝ))
  have hmatch (z : Plane) (hz : z.1 = 0) : N z = D z := by
    have hr (k : ℝ) : reflect k z = z := by ext <;> simp [reflect, hz]
    simp only [N, hr, transformed_combination]
  let J : Plane → Plane →L[ℝ] Plane := fun z ↦ if 0 ≤ z.1 then D z else N z
  have hJ (z : Plane) : HasFDerivAt (glued V) (J z) z := by
    by_cases hz : z.1 = 0
    · simpa [J, hz] using glued_derivative_boundary hz (hV z (by simp [positive, hz]))
    · by_cases hp : 0 < z.1
      · have hpos : positive ∈ 𝓝 z := mem_of_superset
          ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)
          (fun y hy ↦ (show 0 ≤ y.1 from (show 0 < y.1 from hy).le))
        have hloc : glued V =ᶠ[𝓝 z] V := by
          filter_upwards [hpos] with y hy
          have hy' : 0 ≤ y.1 := hy
          simp [glued, hy']
        simpa [J, hp.le] using ((hV z hp.le).hasFDerivAt hpos).congr_of_eventuallyEq hloc
      · have hn : z.1 < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
        have hneg : negative ∈ 𝓝 z := mem_of_superset
          ((isOpen_lt continuous_fst continuous_const).mem_nhds hn)
          (fun y hy ↦ (show y.1 ≤ 0 from (show y.1 < 0 from hy).le))
        have hloc : glued V =ᶠ[𝓝 z] extension V := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hn] with y hy
          simp [glued, not_le.mpr hy]
        simpa [J, not_le.mpr hn] using ((hext z hn.le).hasFDerivAt hneg).congr_of_eventuallyEq hloc
  have hposclosed : IsClosed positive := isClosed_le continuous_const continuous_fst
  have hnegclosed : IsClosed negative := isClosed_le continuous_fst continuous_const
  have hc : Continuous J := by
    apply continuous_if
    · intro z hz
      exact (hmatch z (frontier_le_subset_eq continuous_const continuous_fst hz).symm).symm
    · exact hD.mono (by change closure positive ⊆ positive; rw [hposclosed.closure_eq])
    · apply hN.mono
      apply closure_minimal _ hnegclosed
      intro z hz
      exact le_of_not_ge hz
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  exact ⟨J, ⟨univ, Filter.univ_mem, fun y _ ↦ hJ y⟩, (contDiff_zero.mpr hc).contDiffAt⟩

/-- Positive-side C1 regularity alone suffices for the actual glued C1 flux. -/
theorem contDiff_glued {V : Plane → Plane} (hV : ContDiffOn ℝ 1 V positive) :
    ContDiff ℝ 1 (glued V) := by
  have hu : UniqueDiffOn ℝ positive := by
    have hset : positive = (Ici (0 : ℝ)).prod (univ : Set ℝ) := by
      ext z
      change (0 ≤ z.1) ↔ (0 ≤ z.1 ∧ True)
      simp
    rw [hset]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  exact contDiff_glued_of_jet (fderivWithin ℝ V positive)
    (hV.continuousOn_fderivWithin hu (by norm_num))
    (fun z hz ↦ (hV.differentiableOn (by norm_num) z hz).hasFDerivWithinAt)

end SteklovLean.PlanarFluxOneSided

/-- info: 'SteklovLean.PlanarFluxOneSided.reflected_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxOneSided.reflected_within

/-- info: 'SteklovLean.PlanarFluxOneSided.extension_within_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxOneSided.extension_within_boundary

/-- info: 'SteklovLean.PlanarFluxOneSided.glued_derivative_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxOneSided.glued_derivative_boundary

/-- info: 'SteklovLean.PlanarFluxOneSided.contDiff_glued_of_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxOneSided.contDiff_glued_of_jet

/-- info: 'SteklovLean.PlanarFluxOneSided.contDiff_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarFluxOneSided.contDiff_glued
