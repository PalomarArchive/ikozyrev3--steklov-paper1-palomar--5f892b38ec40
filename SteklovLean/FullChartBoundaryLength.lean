module

public import SteklovLean.FullChartBoundaryTransitionMeasure

@[expose] public section

/-!
# Induced length in the genuine boundary parameter

The density is the square root of the tangential coefficient of the
immersion's first fundamental form. Its identification with the speed of
the actual immersed boundary curve gives the absolute-Jacobian law.
-/

noncomputable section

open Bundle Manifold Set Filter Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.FullChartBoundaryLength

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open ImmersionCoordinates ImmersionInducedMetric ImmersionChartConormal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M] (c : M)
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The actual boundary curve after the original immersion. -/
def immersedCurve (t : ℝ) : Ambient3 := F.toFun (physicalPoint e z c t)

/-- The positive tangential length density, defined from the induced metric. -/
def density (t : ℝ) : ℝ :=
  Real.sqrt (metricCoeff F (halfSpaceBasis e) c 1 1 (physicalPoint e z c t))

private theorem hasDerivAt_linePoint (t : ℝ) :
    HasDerivAt (linePoint e z) (halfSpaceBasis e 1) t := by
  change HasDerivAt (fun s : ℝ ↦ z + s • halfSpaceBasis e 1) (halfSpaceBasis e 1) t
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id t).smul_const (halfSpaceBasis e 1)).const_add z

set_option backward.isDefEq.respectTransparency false in
theorem mfderiv_physicalPoint_one
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).transContinuousLinearEquiv e)
      (physicalPoint e z c) t 1 =
        axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e))
          (halfSpaceBasis e) c 1 (physicalPoint e z c t) := by
  have hp := physicalPoint_mem_source e z c ht
  have hP := (contMDiffAt_physicalPoint e z c hz ht).mdifferentiableAt (by simp)
  have hC := mdifferentiableAt_extChartAt (I := ((𝓡∂ 2).transContinuousLinearEquiv e)) hp
  have he : ((extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c) ∘
      physicalPoint e z c) =ᶠ[𝓝 t] linePoint e z := by
    filter_upwards [(isOpen_parameterDomain e z c hz).mem_nhds ht] with s hs
    exact physicalPoint_coordinates e z c hs
  have hD : mfderiv ((𝓡∂ 2).transContinuousLinearEquiv e) 𝓘(ℝ, E)
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c) (physicalPoint e z c t)
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).transContinuousLinearEquiv e)
        (physicalPoint e z c) t 1) = halfSpaceBasis e 1 := by
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp t hC hP,
      mfderiv_eq_fderiv, he.fderiv_eq]
    exact (hasDerivAt_linePoint e z t).deriv
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hp] at hD
  have h := congrArg
    ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e)) c).symmL ℝ
      (physicalPoint e z c t)) hD
  exact ((trivializationAt E (TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e)) c).symmL_continuousLinearMapAt
    (R := ℝ) hp _).symm.trans h

theorem contDiffAt_immersedCurve
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContDiffAt ℝ 2 (immersedCurve e z c F) t := by
  exact ((F.contMDiff_two.contMDiffAt).comp t
    ((contMDiffAt_physicalPoint_smooth e z c hz ht).of_le (by simp))).contDiffAt

set_option backward.isDefEq.respectTransparency false in
/-- The physical parameter tangent is the very chart axis used by the metric. -/
theorem deriv_immersedCurve
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    deriv (immersedCurve e z c F) t =
      ambientDifferential F (physicalPoint e z c t)
        (axis (I := ((𝓡∂ 2).transContinuousLinearEquiv e))
          (halfSpaceBasis e) c 1 (physicalPoint e z c t)) := by
  have hF := (F.contMDiff_two.contMDiffAt (x := physicalPoint e z c t)).mdifferentiableAt
    (by decide)
  have hP := (contMDiffAt_physicalPoint e z c hz ht).mdifferentiableAt (by simp)
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Ambient3) (F.toFun ∘ physicalPoint e z c) t 1 := by
      rw [mfderiv_eq_fderiv]
      rfl
    _ = ambientDifferential F (physicalPoint e z c t)
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).transContinuousLinearEquiv e)
          (physicalPoint e z c) t 1) :=
      DFunLike.congr_fun (mfderiv_comp t hF hP) 1
    _ = _ := congrArg (ambientDifferential F (physicalPoint e z c t))
      (mfderiv_physicalPoint_one e z c hz ht)

theorem density_pos {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    0 < density e z c F t :=
  Real.sqrt_pos.mpr (metricCoeff_diag_pos F (halfSpaceBasis e) c _
    (physicalPoint_mem_source e z c ht) 1)

/-- The metric density is exactly the speed of the actual immersed curve. -/
theorem density_eq_norm_deriv
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    density e z c F t = ‖deriv (immersedCurve e z c F) t‖ := by
  rw [deriv_immersedCurve e z c F hz ht]
  exact (norm_eq_sqrt_real_inner _).symm

theorem contDiffAt_density
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContDiffAt ℝ 1 (density e z c F) t := by
  have h := ((contMDiffAt_metricCoeff F (halfSpaceBasis e) c _
    (physicalPoint_mem_source e z c ht) 1 1).comp t
      (contMDiffAt_physicalPoint e z c hz ht)).contDiffAt
  exact h.sqrt (ne_of_gt (metricCoeff_diag_pos F (halfSpaceBasis e) c _
    (physicalPoint_mem_source e z c ht) 1))

/-- Compact geometry supplies positive lower and finite upper metric-density bounds. -/
theorem exists_density_bounds
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ t ∈ S, a ≤ density e z c F t ∧ density e z c F t ≤ b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, by norm_num, le_rfl, by simp⟩
  have hc : ContinuousOn (density e z c F) S := fun t ht ↦
    (contDiffAt_density e z c F hz (hSD ht)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne hc
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn hne hc
  exact ⟨density e z c F u, density e z c F v, density_pos e z c F (hSD hu),
    hmin hv, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

variable (w : E) (d : M)

/-- The same immersed boundary curve is read in both actual charts. -/
theorem deriv_immersedCurve_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    deriv (immersedCurve e z c F) t = deriv (transition e z w c d) t •
      deriv (immersedCurve e w d F) (transition e z w c d t) := by
  have he : (immersedCurve e w d F ∘ transition e z w c d) =ᶠ[𝓝 t]
      immersedCurve e z c F := by
    filter_upwards [(isOpen_overlap e z c d hz).mem_nhds ht] with s hs
    exact congrArg F.toFun (physicalPoint_transition e z w c d hz hw hs)
  have hS := ((contDiffAt_immersedCurve e w d F hw
    (transition_mem_overlap e z w c d hz hw ht).1).differentiableAt (by decide)).hasDerivAt
  have hT := ((contDiffAt_transition e z w c d hz ht).differentiableAt (by simp)).hasDerivAt
  exact ((hS.scomp t hT).congr_of_eventuallyEq he.symm).deriv

/-- The induced length density transforms by the actual absolute Jacobian. -/
theorem density_transition
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hw : w ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    density e z c F t = |deriv (transition e z w c d) t| *
      density e w d F (transition e z w c d t) := by
  rw [density_eq_norm_deriv e z c F hz ht.1,
    density_eq_norm_deriv e w d F hw (transition_mem_overlap e z w c d hz hw ht).1,
    deriv_immersedCurve_transition e z c F w d hz hw ht, norm_smul, Real.norm_eq_abs]

end SteklovLean.FullChartBoundaryLength

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryLength.immersedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.immersedCurve

/-- info: 'SteklovLean.FullChartBoundaryLength.density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.density

/-- info: 'SteklovLean.FullChartBoundaryLength.mfderiv_physicalPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.mfderiv_physicalPoint_one

/-- info: 'SteklovLean.FullChartBoundaryLength.contDiffAt_immersedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.contDiffAt_immersedCurve

/-- info: 'SteklovLean.FullChartBoundaryLength.deriv_immersedCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.deriv_immersedCurve

/-- info: 'SteklovLean.FullChartBoundaryLength.density_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.density_pos

/-- info: 'SteklovLean.FullChartBoundaryLength.density_eq_norm_deriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.density_eq_norm_deriv

/-- info: 'SteklovLean.FullChartBoundaryLength.contDiffAt_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.contDiffAt_density

/-- info: 'SteklovLean.FullChartBoundaryLength.exists_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.exists_density_bounds

/-- info: 'SteklovLean.FullChartBoundaryLength.deriv_immersedCurve_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.deriv_immersedCurve_transition

/-- info: 'SteklovLean.FullChartBoundaryLength.density_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryLength.density_transition

end AxiomCheck
