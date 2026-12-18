module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionDifferentialInjective
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# The pullback metric of a genuine immersion

A C² immersion has a C¹ pullback of the Euclidean metric.  This file constructs its pointwise
positive-definite bilinear form and proves the topology-compatibility bound required by Mathlib's
Riemannian metric structure.  No metric or differential-injectivity premise is added.
-/

noncomputable section

open Bornology Function Manifold Set
open scoped Bundle ContDiff Manifold

namespace SteklovLean.HigherCodimensionImmersionPullbackMetric

variable {n : ℕ}

open SteklovLean.HigherCodimensionImmersionCoordinates
open SteklovLean.HigherCodimensionImmersionInducedMetric
open SteklovLean.HigherCodimensionImmersionDifferentialInjective

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

/-- The tangent-space type synonym is canonically continuously linearly equivalent to the model
space.  Making this equivalence explicit avoids installing a competing norm instance on tangent
spaces before the Riemannian metric itself is registered. -/
def tangentModelEquiv (p : M) : TangentSpace I p ≃L[ℝ] E where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Euclidean scalar product pulled back by the differential of an immersion. -/
def pullbackInner (F : C2Immersion n (M := M) I) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let T := tangentModelEquiv (I := I) p
  let L : E →L[ℝ] (AmbientN n) := (ambientDifferential F p).comp T.symm.toContinuousLinearMap
  let B : E →L[ℝ] E →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp
    (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ) L L
  let innerArrow : (TangentSpace I p →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    T.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  (T.arrowCongr innerArrow).symm B

omit [IsManifold I 2 M] [IsManifold I 1 M] in
@[simp]
theorem pullbackInner_apply (F : C2Immersion n (M := M) I) (p : M)
    (v w : TangentSpace I p) :
    pullbackInner F p v w = inner ℝ (ambientDifferential F p v) (ambientDifferential F p w) := by
  simp [pullbackInner]

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem pullbackInner_symm (F : C2Immersion n (M := M) I) (p : M)
    (v w : TangentSpace I p) : pullbackInner F p v w = pullbackInner F p w v := by
  simp only [pullbackInner_apply, real_inner_comm]

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem pullbackInner_pos (F : C2Immersion n (M := M) I) (p : M)
    (v : TangentSpace I p) (hv : v ≠ 0) : 0 < pullbackInner F p v v := by
  rw [pullbackInner_apply, real_inner_self_pos]
  intro hzero
  apply hv
  apply ambientDifferential_injective F p
  simpa using hzero

omit [IsManifold I 2 M] [IsManifold I 1 M] in
theorem pullbackInner_isVonNBounded (F : C2Immersion n (M := M) I) (p : M) :
    IsVonNBounded ℝ {v : TangentSpace I p | pullbackInner F p v v < 1} := by
  let L := ambientDifferential F p
  have hL : Function.Injective L := ambientDifferential_injective F p
  obtain ⟨Linv, hLinv⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hL
  let U : Set (AmbientN n) := {z | inner ℝ z z < 1}
  have hU : IsVonNBounded ℝ U := by
    rw [NormedSpace.isVonNBounded_iff']
    refine ⟨1, ?_⟩
    intro z hz
    change inner ℝ z z < 1 at hz
    rw [real_inner_self_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  apply IsVonNBounded.subset _ (hU.image Linv)
  intro v hv
  refine ⟨L v, ?_, hLinv v⟩
  simpa [U, L, pullbackInner_apply] using hv

/-- The pointwise pullback Riemannian metric. Smoothness is proved separately below. -/
def pullbackRiemannianMetric (F : C2Immersion n (M := M) I) :
    Bundle.RiemannianMetric (fun p : M ↦ TangentSpace I p) where
  inner := pullbackInner F
  symm := pullbackInner_symm F
  pos := pullbackInner_pos F
  continuousAt p := by
    rw [show (fun v => pullbackInner F p v v) =
        (fun v => inner ℝ (ambientDifferential F p v) (ambientDifferential F p v)) from by
      funext v
      exact pullbackInner_apply F p v v]
    exact ((ambientDifferential F p).cont.inner (ambientDifferential F p).cont).continuousAt
  isVonNBounded := pullbackInner_isVonNBounded F

/-- The differential of the immersion in the fixed tangent coordinates based at p₀. -/
def ambientDifferentialInCoordinates (F : C2Immersion n (M := M) I) (p₀ p : M) :
    E →L[ℝ] (AmbientN n) :=
  inTangentCoordinates I 𝓘(ℝ, (AmbientN n)) id F.toFun
    (fun q ↦ mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q) p₀ p

/-- The pullback Euclidean metric in fixed model-space coordinates. -/
def pullbackInnerInCoordinates (F : C2Immersion n (M := M) I) (p₀ p : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp
    (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ)
    (ambientDifferentialInCoordinates F p₀ p)
    (ambientDifferentialInCoordinates F p₀ p)

omit [IsManifold I 2 M] in
theorem pullbackInner_trivializationAt (F : C2Immersion n (M := M) I) (p₀ p : M)
    (hp : p ∈ (trivializationAt E (TangentSpace I) p₀).baseSet) :
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
      p₀ ⟨p, pullbackInner F p⟩).2 = pullbackInnerInCoordinates F p₀ p := by
  have hpChart : p ∈ (chartAt H p₀).source := by
    simpa [TangentSpace] using hp
  have hpInner : p ∈
      (trivializationAt (E →L[ℝ] ℝ) (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀).baseSet := by
    simp [hom_trivializationAt_baseSet, hpChart]
  ext v w
  rw [hom_trivializationAt_apply]
  change
    ((ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀ p p₀ p (pullbackInner F p)) v) w =
      pullbackInnerInCoordinates F p₀ p v w
  unfold ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    ℝ (trivializationAt (E →L[ℝ] ℝ) (fun q : M ↦ TangentSpace I q →L[ℝ] ℝ) p₀) hpInner]
  rw [hom_trivializationAt_apply]
  simp [pullbackInnerInCoordinates, ambientDifferentialInCoordinates, pullbackInner,
    tangentModelEquiv, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
    ambientDifferential, mvfderiv]
  rfl

set_option linter.style.haveILetI false in
/-- A C² immersion induces a genuine C¹ pullback Riemannian metric. -/
def pullbackContMDiffRiemannianMetric (F : C2Immersion n (M := M) I) :
    Bundle.ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p) where
  inner := pullbackInner F
  symm := pullbackInner_symm F
  pos := pullbackInner_pos F
  isVonNBounded := pullbackInner_isVonNBounded F
  contMDiff := by
    intro p₀
    rw [Bundle.contMDiffAt_section]
    have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (AmbientN n)) 1
        (ambientDifferentialInCoordinates F p₀) p₀ := by
      exact F.contMDiff_two.contMDiffAt.mfderiv_const (by norm_num)
    have hmetric : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] E →L[ℝ] ℝ)) 1
        (pullbackInnerInCoordinates F p₀) p₀ := by
      let normL : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let normB : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) := normL
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := normB
      have hPullback : ContDiff ℝ 1
          (fun L : E →L[ℝ] (AmbientN n) ↦
            ContinuousLinearMap.bilinearComp
              (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ) L L) := by
        let A := (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ)
        have hB : @IsBoundedBilinearMap ℝ
            (E →L[ℝ] (AmbientN n)) (E →L[ℝ] (AmbientN n)) (E →L[ℝ] E →L[ℝ] ℝ) _
            normL.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] (AmbientN n))).toModule
            normL.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] (AmbientN n))).toModule
            normB.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ)).toModule
            (fun P : (E →L[ℝ] (AmbientN n)) × (E →L[ℝ] (AmbientN n)) ↦
              (ContinuousLinearMap.bilinearComp A P.1 P.2 :
                E →L[ℝ] E →L[ℝ] ℝ)) := by
          refine {
            add_left := ?_
            smul_left := ?_
            add_right := ?_
            smul_right := ?_
            bound := ?_ }
          · intro L₁ L₂ K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro c L K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro L K₁ K₂
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro c L K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          ·
            refine ⟨max ‖A‖ 1, by positivity, ?_⟩
            intro L K
            simp only [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.opNorm_flip]
            calc
              ‖((A.comp L).flip).comp K‖ ≤ ‖(A.comp L).flip‖ * ‖K‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
              _ = ‖A.comp L‖ * ‖K‖ := by rw [ContinuousLinearMap.opNorm_flip]
              _ ≤ (max ‖A‖ 1 * ‖L‖) * ‖K‖ := by
                gcongr
                exact (ContinuousLinearMap.opNorm_comp_le A L).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg L))
        exact hB.contDiff.comp₂ contDiff_id contDiff_id
      exact hPullback.comp_contMDiffAt hD
    apply hmetric.congr_of_eventuallyEq
    filter_upwards [(trivializationAt E (TangentSpace I) p₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
    exact pullbackInner_trivializationAt F p₀ p hp

set_option linter.style.haveILetI false in
/-- A smooth immersion induces a smooth pullback Riemannian metric.  The
pointwise tensor is the same one used by
`pullbackContMDiffRiemannianMetric`; the additional argument upgrades only
its regularity certificate. -/
def smoothPullbackContMDiffRiemannianMetric
    (F : C2Immersion n (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, (AmbientN n)) ∞ F.toFun) :
    Bundle.ContMDiffRiemannianMetric I ∞ E
      (fun p : M ↦ TangentSpace I p) where
  inner := pullbackInner F
  symm := pullbackInner_symm F
  pos := pullbackInner_pos F
  isVonNBounded := pullbackInner_isVonNBounded F
  contMDiff := by
    intro p₀
    rw [Bundle.contMDiffAt_section]
    have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (AmbientN n)) ∞
        (ambientDifferentialInCoordinates F p₀) p₀ := by
      exact hF.contMDiffAt.mfderiv_const (by simp)
    have hmetric : ContMDiffAt I 𝓘(ℝ, (E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (pullbackInnerInCoordinates F p₀) p₀ := by
      let normL : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) :=
        ContinuousLinearMap.toNormedAddCommGroup
      let normB : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
        ContinuousLinearMap.toNormedAddCommGroup
      letI : NormedAddCommGroup (E →L[ℝ] (AmbientN n)) := normL
      letI : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := normB
      have hPullback : ContDiff ℝ ∞
          (fun L : E →L[ℝ] (AmbientN n) ↦
            ContinuousLinearMap.bilinearComp
              (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ) L L) := by
        let A := (innerSL ℝ : (AmbientN n) →L[ℝ] (AmbientN n) →L[ℝ] ℝ)
        have hB : @IsBoundedBilinearMap ℝ
            (E →L[ℝ] (AmbientN n)) (E →L[ℝ] (AmbientN n)) (E →L[ℝ] E →L[ℝ] ℝ) _
            normL.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] (AmbientN n))).toModule
            normL.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] (AmbientN n))).toModule
            normB.toSeminormedAddCommGroup
            (inferInstance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ)).toModule
            (fun P : (E →L[ℝ] (AmbientN n)) × (E →L[ℝ] (AmbientN n)) ↦
              (ContinuousLinearMap.bilinearComp A P.1 P.2 :
                E →L[ℝ] E →L[ℝ] ℝ)) := by
          refine {
            add_left := ?_
            smul_left := ?_
            add_right := ?_
            smul_right := ?_
            bound := ?_ }
          · intro L₁ L₂ K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro c L K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro L K₁ K₂
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          · intro c L K
            ext v w
            simp [A, ContinuousLinearMap.bilinearComp]
          ·
            refine ⟨max ‖A‖ 1, by positivity, ?_⟩
            intro L K
            simp only [ContinuousLinearMap.bilinearComp, ContinuousLinearMap.opNorm_flip]
            calc
              ‖((A.comp L).flip).comp K‖ ≤ ‖(A.comp L).flip‖ * ‖K‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
              _ = ‖A.comp L‖ * ‖K‖ := by rw [ContinuousLinearMap.opNorm_flip]
              _ ≤ (max ‖A‖ 1 * ‖L‖) * ‖K‖ := by
                gcongr
                exact (ContinuousLinearMap.opNorm_comp_le A L).trans
                  (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg L))
        exact hB.contDiff.comp₂ contDiff_id contDiff_id
      exact hPullback.comp_contMDiffAt hD
    apply hmetric.congr_of_eventuallyEq
    filter_upwards [(trivializationAt E (TangentSpace I) p₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
    exact pullbackInner_trivializationAt F p₀ p hp

/-- Forgetting the extra regularity of the smooth pullback metric recovers
the original `C¹` pullback metric exactly. -/
theorem smoothPullbackContMDiffRiemannianMetric_to_one
    (F : C2Immersion n (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, (AmbientN n)) ∞ F.toFun) :
    ({ smoothPullbackContMDiffRiemannianMetric F hF with
        contMDiff := (smoothPullbackContMDiffRiemannianMetric F hF).contMDiff.of_le
          (by simp) } :
      Bundle.ContMDiffRiemannianMetric I 1 E
        (fun p : M ↦ TangentSpace I p)) =
      pullbackContMDiffRiemannianMetric F := by
  rfl

end SteklovLean.HigherCodimensionImmersionPullbackMetric

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackInner_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackInner_pos

/-- info: 'SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackInner_isVonNBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackInner_isVonNBounded

/-- info: 'SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPullbackMetric.pullbackContMDiffRiemannianMetric

/-- info: 'SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric

/-- info: 'SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric_to_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionPullbackMetric.smoothPullbackContMDiffRiemannianMetric_to_one

end AxiomCheck
