module

public import SteklovLean.FullChartBoundaryTransitionL2
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# L² limits under the physical boundary parameter transition

The previously constructed bounded pullback preserves representative
identities and L² limits. Coefficients continuous on a compact physical
overlap have derived bounds and preserve the pulled-back convergence.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryTransitionLimits

open FullChartBoundaryTransition FullChartBoundaryTransitionL2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set ℝ} (hK : IsCompact K) (hKU : K ⊆ overlap e z c d)

include hz hKU in
private theorem continuousOn_transition : ContinuousOn (transition e z w c d) K :=
  fun _ ht ↦ (contDiffAt_transition e z w c d hz (hKU ht)).continuousAt.continuousWithinAt

include hz hw hK hKU in
/-- Equality of source representatives almost everywhere on the boundary line survives the true compact pullback. -/
theorem ae_eq_pullback {α : Type*} {f g : ℝ → α}
    (hfg : f =ᵐ[(volume : Measure ℝ)] g) :
    f ∘ transition e z w c d =ᵐ[volume.restrict K] g ∘ transition e z w c d := by
  obtain ⟨_, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  exact ae_of_ae_map ((continuousOn_transition e z w c d hz hKU).aemeasurable hK.measurableSet)
    (hfg.filter_mono (Measure.absolutelyContinuous_of_le_smul hB).ae_le)

include hz hw hK hKU in
theorem memLp_pullback {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (f ∘ transition e z w c d) 2 (volume.restrict K) := by
  obtain ⟨_, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map
    ((continuousOn_transition e z w c d hz hKU).aemeasurable hK.measurableSet)

include hz hw hK hKU in
/-- Applying the genuine L² operator to a chosen representative is exactly
the L² class of its literal composition. -/
theorem pullback_toLp
    (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume.restrict K))
    (hT : ∀ f, (T f : ℝ → ℝ) =ᵐ[volume.restrict K]
      fun x ↦ (f : ℝ → ℝ) (transition e z w c d x))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    T (hf.toLp f) = (memLp_pullback e z w c d hz hw hK hKU hf).toLp
      (f ∘ transition e z w c d) := by
  apply Lp.ext
  exact ((hT (hf.toLp f)).trans
    (ae_eq_pullback e z w c d hz hw hK hKU hf.coeFn_toLp)).trans
      (memLp_pullback e z w c d hz hw hK hKU hf).coeFn_toLp.symm

private theorem tendsto_toLp_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : ℕ → α → ℝ} {f : α → ℝ} (hs : ∀ n, MemLp (s n) 2 μ) (hf : MemLp f 2 μ) :
    Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 (hf.toLp f)) ↔
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2 μ).toReal) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← MemLp.toLp_sub, Lp.norm_toLp]
  rfl

include hz hw hK hKU in
/-- Actual boundary L² convergence on the source line survives the
actual one-dimensional parameter change on every compact physical overlap. -/
theorem pullback_tendsto {s : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume : Measure ℝ))
    (hf : MemLp f 2 (volume : Measure ℝ))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n (transition e z w c d x) -
      f (transition e z w c d x)) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
  obtain ⟨T, _, _, hT⟩ := exists_bounded_pullback e z w c d hz hw hK hKU
  have ht := T.continuous.continuousAt.tendsto.comp ((tendsto_toLp_iff hs hf).mpr h)
  simp only [Function.comp_def] at ht
  rw [pullback_toLp e z w c d hz hw hK hKU T (fun q ↦ (hT q).2) hf] at ht
  have ht' := ht.congr fun n ↦ pullback_toLp e z w c d hz hw hK hKU T (fun q ↦ (hT q).2) (hs n)
  exact (tendsto_toLp_iff (fun n ↦ memLp_pullback e z w c d hz hw hK hKU (hs n))
    (memLp_pullback e z w c d hz hw hK hKU hf)).mp ht'

include hz hw hK hKU in
/-- A coefficient continuous only on the compact overlap also preserves
the pulled-back L² convergence. Its L∞ bound is supplied by compactness. -/
theorem weighted_pullback_tendsto (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ K)
    {s : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume : Measure ℝ))
    (hf : MemLp f 2 (volume : Measure ℝ))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume : Measure ℝ)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ ψ x * s n (transition e z w c d x) -
      ψ x * f (transition e z w c d x)) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hψ
  have hψtop : MemLp ψ ⊤ (volume.restrict K) :=
    memLp_top_of_bound (hψ.aestronglyMeasurable hK.measurableSet) D
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hD x hx)
  let P : Lp ℝ 2 (volume.restrict K) →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict K) ⊤ 2 2 (hψtop.toLp ψ)
  have hP {q : ℝ → ℝ} (hq : MemLp q 2 (volume.restrict K)) :
      P (hq.toLp q) = (hψtop.fun_mul (r := 2) hq).toLp (fun x ↦ ψ x * q x) := by
    apply Lp.ext
    have he := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (hψtop.toLp ψ) (hq.toLp q) (r := 2)
    filter_upwards [he, hψtop.coeFn_toLp, hq.coeFn_toLp, (hψtop.fun_mul (r := 2) hq).coeFn_toLp]
      with x hx hψx hqx hpqx
    exact hx.trans (by simp only [hψx, hqx, ContinuousLinearMap.mul_apply', hpqx])
  have hs' := fun n ↦ memLp_pullback e z w c d hz hw hK hKU (hs n)
  have hf' := memLp_pullback e z w c d hz hw hK hKU hf
  have ht := P.continuous.continuousAt.tendsto.comp ((tendsto_toLp_iff hs' hf').mpr
    (pullback_tendsto e z w c d hz hw hK hKU hs hf h))
  change Tendsto (fun n ↦ P ((hs' n).toLp (s n ∘ transition e z w c d))) atTop
    (𝓝 (P (hf'.toLp (f ∘ transition e z w c d)))) at ht
  rw [hP hf'] at ht
  have ht' := ht.congr fun n ↦ hP (hs' n)
  exact (tendsto_toLp_iff (fun n ↦ hψtop.fun_mul (r := 2) (hs' n)) (hψtop.fun_mul (r := 2) hf')).mp ht'

include hz hw hK hKU in
/-- The coefficient bound follows from continuity on the compact overlap. -/
theorem weighted_pullback_memLp (ψ : ℝ → ℝ) (hψ : ContinuousOn ψ K)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun t ↦ ψ t * f (transition e z w c d t)) 2 (volume.restrict K) := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hψ
  have hψtop : MemLp ψ ⊤ (volume.restrict K) :=
    memLp_top_of_bound (hψ.aestronglyMeasurable hK.measurableSet) B
      ((ae_restrict_mem hK.measurableSet).mono fun t ht ↦ hB t ht)
  exact hψtop.fun_mul (r := 2) (memLp_pullback e z w c d hz hw hK hKU hf)

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.ae_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_pullback

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.memLp_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_pullback

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.pullback_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_toLp

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.pullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_tendsto

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.weighted_pullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_pullback_tendsto

/-- info: 'SteklovLean.FullChartBoundaryTransitionLimits.weighted_pullback_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_pullback_memLp

end SteklovLean.FullChartBoundaryTransitionLimits
