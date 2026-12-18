module

public import SteklovLean.FullChartPlaneTransitionBounds

@[expose] public section

/-!
# Bounded L² transport through the actual two-dimensional chart transition

The exact Jacobian change of measure and its geometric compact lower bound
give a bounded pullback from L² of the closed upper half-plane. Consequently
the source interior L² convergence is preserved on each compact overlap.
No integrability or convergence on the lower half-plane is required.
-/

noncomputable section

open Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartPlaneTransitionL2

open FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds
open HalfSpaceW22Extension HalfSpaceWithinGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
  {K : Set CoordinatePlane} (hK : IsCompact K) (hKU : K ⊆ planeOverlap e z c d)

include hz hKU in
private theorem continuousOn_transition : ContinuousOn (planeTransition e z w c d) K :=
  fun _ hx ↦ (contDiffWithinAt_planeTransition e z w c d hz (hKU hx)).continuousWithinAt.mono
    (hKU.trans (planeOverlap_subset_upper e z c d hz))

include hz hK hKU in
/-- The full two-dimensional change of measure uses the true within Jacobian. -/
theorem map_jacobian :
    Measure.map (planeTransition e z w c d)
      ((volume.restrict K).withDensity fun x ↦ ENNReal.ofReal
        |(fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det|) =
      volume.restrict (planeTransition e z w c d '' K) := by
  exact map_withDensity_abs_det_fderiv_eq_addHaar volume hK.measurableSet.nullMeasurableSet
    (fun x hx ↦ ((contDiffWithinAt_planeTransition e z w c d hz (hKU hx)).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.mono (hKU.trans (planeOverlap_subset_upper e z c d hz)))
    ((injOn_planeTransition e z w c d).mono hKU)

include hz hw hK hKU in
/-- A positive Jacobian lower bound controls the mapped measure by the
measure of the upper half-plane, the actual domain of the source weak data. -/
theorem map_le_of_jacobian_lower {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x ∈ K, a ≤ |(fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det|) :
    Measure.map (planeTransition e z w c d) (volume.restrict K) ≤
      ENNReal.ofReal a⁻¹ • volume.restrict upperHalfPlane := by
  let J := fun x ↦ ENNReal.ofReal |(fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane x).det|
  have hm : AEMeasurable (planeTransition e z w c d) (volume.restrict K) :=
    (continuousOn_transition e z w c d hz hKU).aemeasurable hK.measurableSet
  have hmJ : AEMeasurable (planeTransition e z w c d) ((volume.restrict K).withDensity J) :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hμ : ENNReal.ofReal a • volume.restrict K ≤ (volume.restrict K).withDensity J := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact ENNReal.ofReal_le_ofReal (hlower x hx)
  have himg : planeTransition e z w c d '' K ⊆ upperHalfPlane := by
    rintro _ ⟨x, hx, rfl⟩
    exact planeOverlap_subset_upper e w d c hw (planeTransition_mem_overlap e z w c d (hKU hx))
  apply Measure.le_iff.mpr
  intro A hA
  have H := hμ ((planeTransition e z w c d) ⁻¹' A)
  rw [Measure.smul_apply, smul_eq_mul, ← Measure.map_apply_of_aemeasurable hmJ hA] at H
  change ENNReal.ofReal a * (volume.restrict K) ((planeTransition e z w c d) ⁻¹' A) ≤
    (Measure.map (planeTransition e z w c d) ((volume.restrict K).withDensity J)) A at H
  rw [show Measure.map (planeTransition e z w c d) ((volume.restrict K).withDensity J) =
      volume.restrict (planeTransition e z w c d '' K) from map_jacobian e z w c d hz hK hKU] at H
  have H' := H.trans ((Measure.restrict_mono himg (le_refl (volume : Measure CoordinatePlane))) A)
  rw [Measure.map_apply_of_aemeasurable hm hA, Measure.smul_apply, smul_eq_mul]
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc
    _ = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a *
        (volume.restrict K) ((planeTransition e z w c d) ⁻¹' A)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal a)⁻¹ * (volume.restrict upperHalfPlane) A := by gcongr
    _ = _ := by rw [ENNReal.ofReal_inv_of_pos ha]

include hz hw hK hKU in
/-- The finite comparison constant follows from compact chart geometry. -/
theorem exists_map_bound :
    ∃ B : ℝ, 0 < B ∧ Measure.map (planeTransition e z w c d) (volume.restrict K) ≤
      ENNReal.ofReal B • volume.restrict upperHalfPlane := by
  obtain ⟨a, _, ha, _, H⟩ := exists_jacobian_bounds e z w c d hz hK hKU
  exact ⟨a⁻¹, inv_pos.mpr ha, map_le_of_jacobian_lower e z w c d hz hw hK hKU ha
    (fun x hx ↦ (H x hx).1)⟩

include hz hw hK hKU in
/-- Equality of source representatives almost everywhere within the upper
half-plane survives the true compact pullback. -/
theorem ae_eq_pullback {α : Type*} {f g : CoordinatePlane → α}
    (hfg : f =ᵐ[volume.restrict upperHalfPlane] g) :
    f ∘ planeTransition e z w c d =ᵐ[volume.restrict K] g ∘ planeTransition e z w c d := by
  obtain ⟨_, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  exact ae_of_ae_map ((continuousOn_transition e z w c d hz hKU).aemeasurable hK.measurableSet)
    (hfg.filter_mono (Measure.absolutelyContinuous_of_le_smul hB).ae_le)

include hz hw hK hKU in
theorem memLp_pullback {f : CoordinatePlane → ℝ}
    (hf : MemLp f 2 (volume.restrict upperHalfPlane)) :
    MemLp (f ∘ planeTransition e z w c d) 2 (volume.restrict K) := by
  obtain ⟨_, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  exact (hf.of_measure_le_smul ENNReal.ofReal_ne_top hB).comp_of_map
    ((continuousOn_transition e z w c d hz hKU).aemeasurable hK.measurableSet)

include hz hw hK hKU in
/-- Actual compact pullback as a bounded linear map from the source
half-plane L² carrier. The norm bound is derived, not assumed. -/
theorem exists_bounded_pullback :
    ∃ T : Lp ℝ 2 (volume.restrict upperHalfPlane) →L[ℝ] Lp ℝ 2 (volume.restrict K),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Lp ℝ 2 (volume.restrict upperHalfPlane),
        ‖T f‖ ≤ B * ‖f‖ ∧ (T f : CoordinatePlane → ℝ) =ᵐ[volume.restrict K]
          fun x ↦ (f : CoordinatePlane → ℝ) (planeTransition e z w c d x) := by
  classical
  let φ : CoordinatePlane → CoordinatePlane := K.piecewise (planeTransition e z w c d) 0
  have hm : Measurable φ :=
    (continuousOn_transition e z w c d hz hKU).measurable_piecewise
      continuous_zero.continuousOn hK.measurableSet
  have he : φ =ᵐ[volume.restrict K] planeTransition e z w c d := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact piecewise_eq_of_mem K _ _ hx
  obtain ⟨B, _, hB⟩ := exists_map_bound e z w c d hz hw hK hKU
  have hφ : Measure.map φ (volume.restrict K) ≤ ENNReal.ofReal B • volume.restrict upperHalfPlane := by
    rw [Measure.map_congr he]
    exact hB
  let P : Lp ℝ 2 (volume.restrict upperHalfPlane) →L[ℝ] Lp ℝ 2 (Measure.map φ (volume.restrict K)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hφ
  have hMP : MeasurePreserving φ (volume.restrict K) (Measure.map φ (volume.restrict K)) := ⟨hm, rfl⟩
  let T := (Lp.compMeasurePreservingₗᵢ ℝ φ hMP).toContinuousLinearMap.comp P
  refine ⟨T, ‖T‖, norm_nonneg _, fun f ↦ ⟨T.le_opNorm f, ?_⟩⟩
  have hP := hMP.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hφ f)
  have hT := Lp.coeFn_compMeasurePreserving (P f) hMP
  change (Lp.compMeasurePreserving φ hMP (P f) : CoordinatePlane → ℝ) =ᵐ[volume.restrict K] _
  filter_upwards [hT, hP, he] with x hT hP he
  exact hT.trans (hP.trans (congrArg (fun y ↦ (f : CoordinatePlane → ℝ) y) he))

include hz hw hK hKU in
/-- Applying the genuine L² operator to a chosen representative is exactly
the L² class of its literal composition. -/
theorem pullback_toLp
    (T : Lp ℝ 2 (volume.restrict upperHalfPlane) →L[ℝ] Lp ℝ 2 (volume.restrict K))
    (hT : ∀ f, (T f : CoordinatePlane → ℝ) =ᵐ[volume.restrict K]
      fun x ↦ (f : CoordinatePlane → ℝ) (planeTransition e z w c d x))
    {f : CoordinatePlane → ℝ} (hf : MemLp f 2 (volume.restrict upperHalfPlane)) :
    T (hf.toLp f) = (memLp_pullback e z w c d hz hw hK hKU hf).toLp
      (f ∘ planeTransition e z w c d) := by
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
/-- Actual interior L² convergence on the source half-plane survives the
full two-dimensional chart change on every compact physical overlap. -/
theorem pullback_tendsto {s : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n (planeTransition e z w c d x) -
      f (planeTransition e z w c d x)) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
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
theorem weighted_pullback_tendsto (ψ : CoordinatePlane → ℝ) (hψ : ContinuousOn ψ K)
    {s : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ ψ x * s n (planeTransition e z w c d x) -
      ψ x * f (planeTransition e z w c d x)) 2 (volume.restrict K)).toReal) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hψ
  have hψtop : MemLp ψ ⊤ (volume.restrict K) :=
    memLp_top_of_bound (hψ.aestronglyMeasurable hK.measurableSet) D
      ((ae_restrict_mem hK.measurableSet).mono fun x hx ↦ hD x hx)
  let P : Lp ℝ 2 (volume.restrict K) →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict K) ⊤ 2 2 (hψtop.toLp ψ)
  have hP {q : CoordinatePlane → ℝ} (hq : MemLp q 2 (volume.restrict K)) :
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
  change Tendsto (fun n ↦ P ((hs' n).toLp (s n ∘ planeTransition e z w c d))) atTop
    (𝓝 (P (hf'.toLp (f ∘ planeTransition e z w c d)))) at ht
  rw [hP hf'] at ht
  have ht' := ht.congr fun n ↦ hP (hs' n)
  exact (tendsto_toLp_iff (fun n ↦ hψtop.fun_mul (r := 2) (hs' n)) (hψtop.fun_mul (r := 2) hf')).mp ht'

include hz hw in
/-- For a genuine compact overlap cutoff, the localized scalar pullbacks
converge on the entire upper half-plane in its actual L² norm. -/
theorem localizedPullback_tendsto {χ : CoordinatePlane → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ∩ upperHalfPlane ⊆ planeOverlap e z c d)
    {s : ℕ → CoordinatePlane → ℝ} {f : CoordinatePlane → ℝ}
    (hs : ∀ n, MemLp (s n) 2 (volume.restrict upperHalfPlane))
    (hf : MemLp f 2 (volume.restrict upperHalfPlane))
    (h : Tendsto (fun n ↦ (eLpNorm (fun x ↦ s n x - f x) 2
      (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm (fun x ↦ localizedPullback e z w c d χ (s n) x -
      localizedPullback e z w c d χ f x) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  let K : Set CoordinatePlane := tsupport χ ∩ upperHalfPlane
  have hK : IsCompact K := hχc.inter_right isClosed_upper
  have hp := weighted_pullback_tendsto e z w c d hz hw hK hχU χ hχ.continuousOn hs hf h
  refine hp.congr fun n ↦ congrArg ENNReal.toReal ?_
  symm
  let q : CoordinatePlane → ℝ := fun x ↦ χ x * s n (planeTransition e z w c d x) -
    χ x * f (planeTransition e z w c d x)
  change eLpNorm q 2 (volume.restrict upperHalfPlane) = eLpNorm q 2 (volume.restrict K)
  have he : q =ᵐ[volume.restrict upperHalfPlane] K.indicator q := by
    filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
    by_cases hxK : x ∈ K
    · exact (indicator_of_mem hxK q).symm
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hxt ↦ hxK ⟨hxt, hx⟩)
      simp only [q, hzero, zero_mul, sub_self, indicator_of_notMem hxK]
  rw [eLpNorm_congr_ae he, eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr (show K ⊆ upperHalfPlane from inter_subset_right)]

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.map_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_jacobian

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.map_le_of_jacobian_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_le_of_jacobian_lower

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.exists_map_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_map_bound

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.ae_eq_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_eq_pullback

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.memLp_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms memLp_pullback

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.exists_bounded_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_bounded_pullback

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.pullback_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_toLp

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.pullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pullback_tendsto

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.weighted_pullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weighted_pullback_tendsto

/-- info: 'SteklovLean.FullChartPlaneTransitionL2.localizedPullback_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localizedPullback_tendsto

end SteklovLean.FullChartPlaneTransitionL2
