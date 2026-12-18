module

public import SteklovLean.HalfSpaceWeakFirstCalculus

@[expose] public section

/-! # Weak and one-sided C1 tests for the existing half-plane Green identities
The test approximation converges in its actual first-order energy and in the
already constructed boundary trace. No second derivatives of the test, smooth
extension across the boundary, or new Green assumption on geometric inputs is
needed. The abstract transfer lemma retains its smooth Green premise; the
corollaries use the previously proved Green constructors.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal
namespace SteklovLean.HalfSpaceWeakGreenTests
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWeakFirstApprox
open HalfSpaceWeakFirstTrace HalfSpaceWeakFirstCalculus HalfSpaceWithinGreen
open HalfSpaceGreenDensityTransfer

variable {f d φ : CoordinatePlane → ℝ} {b : ℝ → ℝ}
  {v : Fin 2 → CoordinatePlane → ℝ}

/-- All three pairings with a genuine weak first-order test are integrable. -/
theorem integrable_pairings (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hd : MemLp d 2 (volume.restrict upperHalfPlane)) (hb : MemLp b 2 volume)
    (B : Approx φ v) (i : Fin 2) :
    Integrable (fun x ↦ f x * v i x) (volume.restrict upperHalfPlane) ∧
      Integrable (fun x ↦ d x * φ x) (volume.restrict upperHalfPlane) ∧
      Integrable (fun t ↦ b t * trace B t) volume :=
  ⟨hf.integrable_mul (B.first_memLp i), hd.integrable_mul B.value_memLp,
    hb.integrable_mul (Lp.memLp (trace B))⟩

/-- A smooth-test Green identity extends to every actual first-order test
approximation, with its original boundary trace. -/
theorem green_of_approx (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hd : MemLp d 2 (volume.restrict upperHalfPlane)) (hb : MemLp b 2 volume)
    (i : Fin 2)
    (H : ∀ (ψ : CoordinatePlane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
        -(if i = 0 then boundaryPairing b ψ else 0) -
          ∫ x, d x * ψ x ∂(volume.restrict upperHalfPlane))
    (B : Approx φ v) :
    (∫ x, f x * v i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then ∫ t, b t * trace B t else 0) -
        ∫ x, d x * φ x ∂(volume.restrict upperHalfPlane) := by
  have hl := integral_mul_tendsto hf (fun n ↦ B.seq_first_memLp n i)
    (B.first_memLp i) (B.tendsto_first i)
  have hr := integral_mul_tendsto hd B.seq_value_memLp B.value_memLp B.tendsto_value
  have ht := integral_mul_tendsto hb
    (fun n ↦ memLp_boundary (B.seq_contDiff n).continuous.continuousOn
      (B.seq_hasCompactSupport n) 2) (Lp.memLp (trace B)) (tendsto_boundary B)
  simp only [mul_comm] at hl hr ht
  have hi : Tendsto (fun n ↦ if i = 0 then boundaryPairing b (B.seq n) else (0 : ℝ))
      atTop (𝓝 (if i = 0 then ∫ t, b t * trace B t else 0)) := by
    by_cases h : i = 0
    · simpa only [h, ite_true, boundaryPairing] using ht
    · simpa only [h, ite_false] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hl ((hi.neg.sub hr).congr
    (fun n ↦ (H (B.seq n) (B.seq_contDiff n) (B.seq_hasCompactSupport n)).symm))

/-- Compact tests that are C1 only on the closed half-plane are admissible.
The derivative is taken within that half-plane and the trace is literal. -/
theorem green_within (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (hd : MemLp d 2 (volume.restrict upperHalfPlane)) (hb : MemLp b 2 volume)
    (i : Fin 2)
    (H : ∀ (ψ : CoordinatePlane → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, f x * fderiv ℝ ψ x (coordinateAxis i) ∂(volume.restrict upperHalfPlane)) =
        -(if i = 0 then boundaryPairing b ψ else 0) -
          ∫ x, d x * ψ x ∂(volume.restrict upperHalfPlane))
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    (∫ x, f x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then boundaryPairing b φ else 0) -
        ∫ x, d x * φ x ∂(volume.restrict upperHalfPlane) := by
  have h := green_of_approx hf hd hb i H (withinApprox hφ hφc)
  have he : (∫ t, b t * trace (withinApprox hφ hφc) t) = boundaryPairing b φ := by
    apply integral_congr_ae
    exact (trace_withinApprox hφ hφc).mono fun t ht ↦ congrArg (b t * ·) ht
  rw [he] at h
  exact h

/-- The genuine first-order constructor gives Green for two weak inputs. -/
theorem firstGreen {g : Fin 2 → CoordinatePlane → ℝ}
    (A : Approx f g) (B : Approx φ v) (i : Fin 2) :
    (∫ x, f x * v i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then ∫ t, trace A t * trace B t else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) :=
  green_of_approx A.value_memLp (A.first_memLp i) (Lp.memLp (trace A)) i
    (fun _ hψ hψc ↦ HalfSpaceWeakFirstGreen.firstGreen A i hψ hψc) B

/-- The existing W22 value Green formula admits every weak first-order test. -/
theorem upperFirstGreen {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : UpperGreenW22Data f g h) (B : Approx φ v) (i : Fin 2) :
    (∫ x, f x * v i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then ∫ t, A.valueTrace t * trace B t else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) :=
  green_of_approx A.value_memLp (A.first_memLp i) A.valueTrace_memLp i (A.firstGreen i) B

/-- The existing W22 derivative Green formula admits every weak first-order test. -/
theorem upperSecondGreen {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : UpperGreenW22Data f g h) (B : Approx φ v) (j i : Fin 2) :
    (∫ x, g j x * v i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then ∫ t, A.firstTrace j t * trace B t else 0) -
        ∫ x, h j i x * φ x ∂(volume.restrict upperHalfPlane) :=
  green_of_approx (A.first_memLp j) (A.second_memLp j i) (A.firstTrace_memLp j) i
    (A.secondGreen j i) B

/-- The actual W22 value trace is retained for one-sided compact C1 tests. -/
theorem upperFirstGreen_within {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : UpperGreenW22Data f g h) (i : Fin 2)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    (∫ x, f x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then boundaryPairing A.valueTrace φ else 0) -
        ∫ x, g i x * φ x ∂(volume.restrict upperHalfPlane) :=
  green_within A.value_memLp (A.first_memLp i) A.valueTrace_memLp i (A.firstGreen i) hφ hφc

/-- The actual W22 first traces are retained for one-sided compact C1 tests. -/
theorem upperSecondGreen_within {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (A : UpperGreenW22Data f g h) (j i : Fin 2)
    (hφ : ContDiffOn ℝ 1 φ upperHalfPlane) (hφc : HasCompactSupport φ) :
    (∫ x, g j x * withinPartial φ i x ∂(volume.restrict upperHalfPlane)) =
      -(if i = 0 then boundaryPairing (A.firstTrace j) φ else 0) -
        ∫ x, h j i x * φ x ∂(volume.restrict upperHalfPlane) :=
  green_within (A.first_memLp j) (A.second_memLp j i) (A.firstTrace_memLp j) i
    (A.secondGreen j i) hφ hφc

end SteklovLean.HalfSpaceWeakGreenTests

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.integrable_pairings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.integrable_pairings

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.green_of_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.green_of_approx

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.green_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.green_within

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.firstGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.firstGreen

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.upperFirstGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.upperFirstGreen

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.upperSecondGreen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.upperSecondGreen

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.upperFirstGreen_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.upperFirstGreen_within

/-- info: 'SteklovLean.HalfSpaceWeakGreenTests.upperSecondGreen_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakGreenTests.upperSecondGreen_within
