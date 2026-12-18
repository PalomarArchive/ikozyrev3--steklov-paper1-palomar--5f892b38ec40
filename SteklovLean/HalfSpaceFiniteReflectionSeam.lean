module

public import SteklovLean.HalfSpaceFiniteReflectionIntegral

@[expose] public section

/-!
# Closing a finite weak jet across the half-space seam

A finite upper-half-plane jet is supplied with its genuine one-sided Green
identities.  The arbitrary-order reflection coefficients cancel every normal
boundary trace, producing a genuine full-plane weak jet.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

namespace SteklovLean.HalfSpaceFiniteReflectionSeam

open WeakDeriv
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceFiniteReflectionCoefficients
open HalfSpaceFiniteReflectionExtension
open HalfSpaceFiniteReflectionIntegral

set_option autoImplicit false

local notation "ν" => volume.restrict upperHalfPlane
local notation "ν₋" => volume.restrict openLowerHalfPlane

/-- Number of boundary-normal coordinate indices in a derivative word. -/
def normalMultiplicity (directions : List (Fin 2)) : ℕ :=
  directions.count 0

@[simp] theorem normalMultiplicity_nil : normalMultiplicity [] = 0 := rfl

@[simp] theorem normalMultiplicity_cons (i : Fin 2) (directions : List (Fin 2)) :
    normalMultiplicity (i :: directions) =
      (if i = 0 then 1 else 0) + normalMultiplicity directions := by
  by_cases hi : i = 0 <;> simp [normalMultiplicity, hi]
  omega

theorem normalMultiplicity_le_length (directions : List (Fin 2)) :
    normalMultiplicity directions ≤ directions.length := by
  exact List.count_le_length

/-- One-sided Green data for every link of a finite weak jet. -/
structure UpperGreenFiniteJet (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ) where
  trace : List (Fin 2) → ℝ → ℝ
  memLp : ∀ directions, directions.length ≤ depth → MemLp (jet directions) 2 ν
  green : ∀ directions (i : Fin 2), directions.length < depth →
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, jet directions x * fderiv ℝ φ x (coordinateAxis i) ∂ν) =
        -(if i = 0 then boundaryPairing (trace directions) φ else 0) -
          ∫ x, jet (i :: directions) x * φ x ∂ν

/-- Reflect a finite jet slot according to the number of normal indices in
its derivative word. -/
def extendJet (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) : CoordinatePlane → ℝ :=
  reflectedExtension depth (normalMultiplicity directions) (jet directions)

/-- Compact support of a finite-jet slot survives its canonical reflection. -/
theorem extendJet_hasCompactSupport (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2))
    (hcompact : HasCompactSupport (jet directions)) :
    HasCompactSupport (extendJet depth jet directions) :=
  reflectedExtension_hasCompactSupport depth
    (normalMultiplicity directions) hcompact

@[simp] theorem extendJet_of_mem_upper (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) {x : CoordinatePlane} (hx : x ∈ upperHalfPlane) :
    extendJet depth jet directions x = jet directions x :=
  reflectedExtension_of_mem_upper depth _ _ hx

theorem extendJet_of_mem_lower (depth : ℕ)
    (jet : List (Fin 2) → CoordinatePlane → ℝ)
    (directions : List (Fin 2)) {x : CoordinatePlane} (hx : x ∈ openLowerHalfPlane) :
    extendJet depth jet directions x =
      reflectedLower depth (normalMultiplicity directions) (jet directions) x := by
  have hxneg : ¬ 0 ≤ x 0 := not_le.mpr hx
  simp [extendJet, reflectedExtension, hxneg]

private theorem lower_branch_green
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (i : Fin 2)
    (hlen : directions.length < depth) (l : Fin (depth + 1))
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, jet directions (normalRescale (scale depth l) x) *
        fderiv ℝ φ x (coordinateAxis i) ∂ν₋) =
      jacobianDirectionScale (scale depth l) i *
        (-(if i = 0 then boundaryPairing (data.trace directions) φ else 0) -
          ∫ y, jet (i :: directions) y *
            pullbackTest (scale depth l) φ y ∂ν) := by
  rw [integral_comp_mul_fderiv_axis_restrict_openLower
    (scale_pos depth l) (data.memLp directions hlen.le) hφ hφc i,
    data.green directions i hlen (pullbackTest (scale depth l) φ)
      (contDiff_pullbackTest hφ)
      (hasCompactSupport_pullbackTest (scale_pos depth l).ne' hφc),
    boundaryPairing_pullbackTest]

/-- The reflected lower branches satisfy the weak derivative identity, with
exactly the upper normal trace left over for cancellation at the seam. -/
theorem lower_pairing
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (i : Fin 2)
    (hlen : directions.length < depth)
    {φ : CoordinatePlane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ x, reflectedLower depth (normalMultiplicity directions) (jet directions) x *
        fderiv ℝ φ x (coordinateAxis i) ∂ν₋) =
      (if i = 0 then boundaryPairing (data.trace directions) φ else 0) -
        ∫ x, reflectedLower depth (normalMultiplicity (i :: directions))
          (jet (i :: directions)) x * φ x ∂ν₋ := by
  have hcur := data.memLp directions hlen.le
  have hnext := data.memLp (i :: directions) (by simp; omega)
  rw [integral_reflectedLower_mul_fderiv_axis depth
      (normalMultiplicity directions) hcur hφ hφc i,
    integral_reflectedLower_mul depth (normalMultiplicity (i :: directions))
      hnext hφ.continuous hφc]
  simp_rw [lower_branch_green data directions i hlen _ hφ hφc]
  simp_rw [integral_comp_mul_restrict_openLower (scale_pos depth _)
    hnext hφ.continuous]
  by_cases hi : i = 0
  · subst i
    simp only [if_pos, jacobianDirectionScale,
      normalMultiplicity_cons, zero_add]
    rw [Nat.add_comm 1 (normalMultiplicity directions)]
    let m := normalMultiplicity directions
    let T₀ := boundaryPairing (data.trace directions) φ
    let J : Fin (depth + 1) → ℝ := fun l ↦
      ∫ y, jet (0 :: directions) y * pullbackTest (scale depth l) φ y ∂ν
    have hmle : m ≤ depth :=
      (normalMultiplicity_le_length directions).trans hlen.le
    have hmoment : ∑ l : Fin (depth + 1),
        coefficient depth l * node depth l ^ m = 1 :=
      coefficient_moment_of_le depth m hmle
    have hnextsum :
        (∑ l : Fin (depth + 1),
          coefficient depth l * node depth l ^ (m + 1) *
            (scale depth l * J l)) =
          -(∑ l : Fin (depth + 1),
            coefficient depth l * node depth l ^ m * J l) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [pow_succ]
      calc
        coefficient depth l * (node depth l ^ m * node depth l) *
            (scale depth l * J l) =
            coefficient depth l * node depth l ^ m *
              (node depth l * scale depth l) * J l := by ring
        _ = -(coefficient depth l * node depth l ^ m * J l) := by
          rw [node_mul_scale]
          ring
    change (∑ l : Fin (depth + 1),
      coefficient depth l * node depth l ^ m *
        (-1 * (-T₀ - J l))) =
      T₀ - ∑ l : Fin (depth + 1),
        coefficient depth l * node depth l ^ (m + 1) *
          (scale depth l * J l)
    rw [hnextsum]
    calc
      (∑ l : Fin (depth + 1),
          coefficient depth l * node depth l ^ m *
            (-1 * (-T₀ - J l))) =
          (∑ l : Fin (depth + 1),
            coefficient depth l * node depth l ^ m) * T₀ +
          ∑ l : Fin (depth + 1),
            coefficient depth l * node depth l ^ m * J l := by
              calc
                _ = ∑ l : Fin (depth + 1),
                    (coefficient depth l * node depth l ^ m * T₀ +
                      coefficient depth l * node depth l ^ m * J l) := by
                        apply Finset.sum_congr rfl
                        intro l _
                        ring
                _ = (∑ l : Fin (depth + 1),
                      coefficient depth l * node depth l ^ m * T₀) +
                    ∑ l : Fin (depth + 1),
                      coefficient depth l * node depth l ^ m * J l :=
                        Finset.sum_add_distrib
                _ = _ := by rw [Finset.sum_mul]
      _ = T₀ + ∑ l : Fin (depth + 1),
          coefficient depth l * node depth l ^ m * J l := by rw [hmoment, one_mul]
      _ = T₀ - -(∑ l : Fin (depth + 1),
          coefficient depth l * node depth l ^ m * J l) := by ring
  · simp only [hi, if_false, jacobianDirectionScale,
      normalMultiplicity_cons, zero_add, sub_zero, neg_zero]
    rw [zero_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- Every link of the reflected finite jet is a genuine whole-plane weak
derivative. -/
theorem global_weak_link
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (i : Fin 2)
    (hlen : directions.length < depth) :
    HasWeakLineDerivAt volume
      (extendJet depth jet directions)
      (extendJet depth jet (i :: directions)) (coordinateAxis i) := by
  intro φ hφ hφc
  have hcur := data.memLp directions hlen.le
  have hnext := data.memLp (i :: directions) (by simp; omega)
  have hdcont : Continuous (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) :=
    (EuclideanClosable.contDiff_fderiv_apply hφ (coordinateAxis i)).continuous
  have hdc : HasCompactSupport (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) :=
    EuclideanClosable.hasCompactSupport_fderiv_apply hφc (coordinateAxis i)
  have hdmem : MemLp (fun x ↦ fderiv ℝ φ x (coordinateAxis i)) 2 volume :=
    hdcont.memLp_of_hasCompactSupport hdc
  have hφmem : MemLp φ 2 volume :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hintL : Integrable (fun x ↦ extendJet depth jet directions x *
      fderiv ℝ φ x (coordinateAxis i)) volume :=
    (memLp_reflectedExtension depth (normalMultiplicity directions) hcur).integrable_mul hdmem
  have hintR : Integrable (fun x ↦ extendJet depth jet (i :: directions) x * φ x)
      volume :=
    (memLp_reflectedExtension depth (normalMultiplicity (i :: directions)) hnext).integrable_mul
      hφmem
  rw [integral_split_upper_lower hintL, integral_split_upper_lower hintR]
  have hUpperL :
      (∫ x, extendJet depth jet directions x * fderiv ℝ φ x (coordinateAxis i) ∂ν) =
        ∫ x, jet directions x * fderiv ℝ φ x (coordinateAxis i) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendJet_of_mem_upper depth jet directions hx]
  have hUpperR :
      (∫ x, extendJet depth jet (i :: directions) x * φ x ∂ν) =
        ∫ x, jet (i :: directions) x * φ x ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    rw [extendJet_of_mem_upper depth jet (i :: directions) hx]
  have hLowerL :
      (∫ x, extendJet depth jet directions x * fderiv ℝ φ x (coordinateAxis i) ∂ν₋) =
        ∫ x, reflectedLower depth (normalMultiplicity directions) (jet directions) x *
          fderiv ℝ φ x (coordinateAxis i) ∂ν₋ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendJet_of_mem_lower depth jet directions hx]
  have hLowerR :
      (∫ x, extendJet depth jet (i :: directions) x * φ x ∂ν₋) =
        ∫ x, reflectedLower depth (normalMultiplicity (i :: directions))
          (jet (i :: directions)) x * φ x ∂ν₋ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_openLowerHalfPlane] with x hx
    rw [extendJet_of_mem_lower depth jet (i :: directions) hx]
  rw [hUpperL, data.green directions i hlen φ hφ hφc,
    hLowerL, lower_pairing data directions i hlen hφ hφc,
    hUpperR, hLowerR]
  ring

theorem extendJet_memLp
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (hlen : directions.length ≤ depth) :
    MemLp (extendJet depth jet directions) 2 volume :=
  memLp_reflectedExtension depth (normalMultiplicity directions)
    (data.memLp directions hlen)

/-- Compact-local form consumed directly by the arbitrary finite-jet Sobolev
machinery. -/
theorem global_weak_link_locallyL2
    {depth : ℕ} {jet : List (Fin 2) → CoordinatePlane → ℝ}
    (data : UpperGreenFiniteJet depth jet)
    (directions : List (Fin 2)) (i : Fin 2)
    (hlen : directions.length < depth) :
    HasWeakLineDerivAtOnLocallyL2 volume
      (extendJet depth jet directions)
      (extendJet depth jet (i :: directions)) (coordinateAxis i) univ := by
  refine ⟨fun φ hφ hφc _ ↦ global_weak_link data directions i hlen φ hφ hφc, ?_⟩
  intro K _ _
  exact ⟨(extendJet_memLp data directions hlen.le).restrict K,
    (extendJet_memLp data (i :: directions) (by simp; omega)).restrict K⟩

end SteklovLean.HalfSpaceFiniteReflectionSeam

section AxiomCheck

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSeam.global_weak_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSeam.global_weak_link

/-- info: 'SteklovLean.HalfSpaceFiniteReflectionSeam.global_weak_link_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceFiniteReflectionSeam.global_weak_link_locallyL2

end AxiomCheck
