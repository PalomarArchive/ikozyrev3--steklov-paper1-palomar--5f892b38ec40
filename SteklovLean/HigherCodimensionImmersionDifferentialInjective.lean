module

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import SteklovLean.HigherCodimensionImmersionInducedMetric
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

/-!
This file is generated from the corresponding fixed-dimensional immersion module by
`scripts/make_higher_codim_geometry.py`.  It keeps the same proofs while replacing
the fixed ambient space by `EuclideanSpace ℝ (Fin n)`.
-/

/-!
# Injectivity of the differential of a genuine immersion

Mathlib's immersion predicate is defined by an exact local normal form in compatible extended
charts.  This file differentiates that normal form and proves that the manifold differential is
injective.  In particular, the theorem is derived from `IsImmersion`; differential injectivity is
not accepted as an additional premise.
-/

noncomputable section

open Function Manifold Set
open scoped ContDiff Manifold

namespace SteklovLean.HigherCodimensionImmersionDifferentialInjective

variable {n : ℕ}

open SteklovLean.HigherCodimensionImmersionCoordinates
open SteklovLean.HigherCodimensionImmersionInducedMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The vector-valued differential of a genuine C² immersion is injective at every point.

The proof differentiates the chart identity in `IsImmersionAtOfComplement.writtenInCharts`.
The differential of the source chart and its inverse cancel, while the normal-form map
`u ↦ equiv (u, 0)` is injective. -/
theorem ambientDifferential_injective (F : C2Immersion n (M := M) I) (p : M) :
    Function.Injective (ambientDifferential F p) := by
  let h₀ := F.isImmersion.isImmersionAt p
  let h := h₀.isImmersionAtOfComplement_complement
  have hdom₁ : h.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) h.domChart_mem_maximalAtlas
  have hcod₁ : h.codChart ∈
      IsManifold.maximalAtlas 𝓘(ℝ, (AmbientN n)) 1 (AmbientN n) :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) h.codChart_mem_maximalAtlas
  let u₀ : E := h.domChart.extend I p
  let s : Set E := (h.domChart.extend I).target
  have hpdom : p ∈ h.domChart.source := h.mem_domChart_source
  have hu₀ : u₀ ∈ s := by
    exact (h.domChart.extend I).map_source (by simpa using hpdom)
  let incl : E →L[ℝ] E × h₀.complement := ContinuousLinearMap.inl ℝ E h₀.complement
  let normal : E →L[ℝ] (AmbientN n) := h.equiv.toContinuousLinearMap.comp incl
  have hnormal_injective : Function.Injective normal := by
    intro u v huv
    apply_fun h.equiv.symm at huv
    simpa [normal, incl] using congrArg Prod.fst huv
  let chartMap : E → (AmbientN n) :=
    (h.codChart.extend 𝓘(ℝ, (AmbientN n))) ∘ F.toFun ∘ (h.domChart.extend I).symm
  have hs_unique : UniqueDiffWithinAt ℝ s u₀ := by
    apply (uniqueDiffWithinAt_congr
      (h.domChart.nhdsWithin_extend_target_eq (I := I) hpdom)).mpr
    exact I.uniqueDiffOn u₀ (h.domChart.extend_target_subset_range hu₀)
  have hlocal_s : fderivWithin ℝ chartMap s u₀ = normal := by
    rw [fderivWithin_congr' h.writtenInCharts hu₀]
    exact normal.hasFDerivAt.hasFDerivWithinAt.fderivWithin hs_unique
  have hlocal_range :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀ = normal := by
    rw [mfderivWithin_eq_fderivWithin]
    rw [← fderivWithin_congr_set
      (h.domChart.extend_target_eventuallyEq (I := I) hpdom)]
    exact hlocal_s
  have hdomInv : MDifferentiableWithinAt 𝓘(ℝ, E) I
      (h.domChart.extend I).symm (range I) u₀ :=
    mdifferentiableWithinAt_extend_symm hdom₁ hu₀
  let q : M := (h.domChart.extend I).symm u₀
  have hq_p : q = p := by
    exact (h.domChart.extend I).left_inv (by simpa using hpdom)
  have hqdom : q ∈ h.domChart.source := by
    rw [hq_p]
    exact hpdom
  have hFq : MDifferentiableAt I 𝓘(ℝ, (AmbientN n)) F.toFun q :=
    F.contMDiff_two.mdifferentiableAt (by norm_num)
  have hcodq : MDifferentiableAt 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
      (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q) := by
    rw [hq_p]
    exact h.codChart.mdifferentiableAt_extend hcod₁ h.mem_codChart_source
  have hcodFq : MDifferentiableAt I 𝓘(ℝ, (AmbientN n))
      ((h.codChart.extend 𝓘(ℝ, (AmbientN n))) ∘ F.toFun) q :=
    hcodq.comp q hFq
  have hchain_local :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀ =
        (mfderiv I 𝓘(ℝ, (AmbientN n))
          ((h.codChart.extend 𝓘(ℝ, (AmbientN n))) ∘ F.toFun) q).comp
          (mfderivWithin 𝓘(ℝ, E) I (h.domChart.extend I).symm (range I) u₀) := by
    have hchain := mfderiv_comp_mfderivWithin u₀ hcodFq hdomInv
      (I.uniqueMDiffOn u₀ (h.domChart.extend_target_subset_range hu₀))
    simpa [chartMap, q, Function.comp_def] using hchain
  have hchain_cod :
      mfderiv I 𝓘(ℝ, (AmbientN n))
          ((h.codChart.extend 𝓘(ℝ, (AmbientN n))) ∘ F.toFun) q =
        (mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
          (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q)).comp
          (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q) :=
    mfderiv_comp q hcodq hFq
  have hdom_cancel :
      (mfderivWithin 𝓘(ℝ, E) I (h.domChart.extend I).symm (range I) u₀).comp
          (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q) =
        ContinuousLinearMap.id ℝ (TangentSpace I q) := by
    simpa [q] using
      mfderivWithin_extend_symm_comp_mfderiv_extend hdom₁ hu₀
  have hdom_injective : Function.Injective
      (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q) :=
    (isInvertible_mfderiv_extend hdom₁ hqdom).injective
  have hlocal_injective : Function.Injective
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀) := by
    rw [hlocal_range]
    exact hnormal_injective
  have hlocal_dom :
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀).comp
        (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q) =
      (mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
          (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q)).comp
        (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q) := by
    calc
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀).comp
          (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q) =
        (((mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
              (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q)).comp
            (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q)).comp
          (mfderivWithin 𝓘(ℝ, E) I (h.domChart.extend I).symm (range I) u₀)).comp
            (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q) := by
              rw [hchain_local, hchain_cod]
      _ = ((mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
              (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q)).comp
            (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q)).comp
          ((mfderivWithin 𝓘(ℝ, E) I (h.domChart.extend I).symm (range I) u₀).comp
            (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q)) := by
              exact ContinuousLinearMap.comp_assoc _ _ _
      _ = (mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
              (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q)).comp
            (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q) := by
              rw [hdom_cancel, ContinuousLinearMap.comp_id]
  have hmf_injective : Function.Injective
      (mfderiv I 𝓘(ℝ, (AmbientN n)) F.toFun q) := by
    intro v w hvw
    apply hdom_injective
    apply hlocal_injective
    change
      ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀).comp
        (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q)) v =
      ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, (AmbientN n)) chartMap (range I) u₀).comp
        (mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) q)) w
    rw [hlocal_dom]
    exact congrArg
      (fun z ↦ mfderiv 𝓘(ℝ, (AmbientN n)) 𝓘(ℝ, (AmbientN n))
        (h.codChart.extend 𝓘(ℝ, (AmbientN n))) (F.toFun q) z) hvw
  have hambient_q : Function.Injective (ambientDifferential F q) := by
    unfold ambientDifferential mvfderiv
    exact (NormedSpace.fromTangentSpace (F.toFun q)).injective.comp hmf_injective
  rw [hq_p] at hambient_q
  exact hambient_q

end SteklovLean.HigherCodimensionImmersionDifferentialInjective

section AxiomCheck

/-- info: 'SteklovLean.HigherCodimensionImmersionDifferentialInjective.ambientDifferential_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HigherCodimensionImmersionDifferentialInjective.ambientDifferential_injective

end AxiomCheck
