module

public import SteklovLean.FullChartBoundaryLength

@[expose] public section

/-!
# Boundary length from an arbitrary intrinsic metric

The metric is a genuine C¹ Riemannian metric on the tangent bundle. The
boundary parameter, its transition and its tangent come from the actual
manifold charts already constructed in the weighted development. No
ambient immersion is required. The density and its Jacobian law are
derived from this metric, rather than assumed as boundary data.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianBoundaryLength

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open ImmersionChartConormal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

variable (g : ContMDiffRiemannianMetric ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
  (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p))

/-- The intrinsic metric coefficient in the existing physical chart frame. -/
def metricCoeff (c : M) (i j : Fin 2) (p : M) : ℝ :=
  g.inner p (axis («I» := I) (halfSpaceBasis e) c i p)
    (axis («I» := I) (halfSpaceBasis e) c j p)

theorem metricCoeff_diag_pos (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (i : Fin 2) :
    0 < metricCoeff e g c i i p :=
  g.pos p _ (axis_ne_zero (halfSpaceBasis e) c p hp i)

theorem contMDiffAt_metricCoeff (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 1 (metricCoeff e g c i j) p := by
  let : RiemannianBundle (fun q : M ↦ TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (fun q : M ↦ TangentSpace I q) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  let τ := trivializationAt E (TangentSpace I) c
  exact RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame τ (halfSpaceBasis e) I i j
    (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n := 1) hp i)
    (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n := 1) hp j)

/-- The length density of the actual boundary parameter, computed in `g`. -/
def density (z : E) (c : M) (t : ℝ) : ℝ :=
  Real.sqrt (metricCoeff e g c 1 1 (physicalPoint e z c t))

theorem density_pos (z : E) (c : M) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    0 < density e g z c t :=
  Real.sqrt_pos.mpr (metricCoeff_diag_pos e g c _ (physicalPoint_mem_source e z c ht) 1)

theorem contDiffAt_density (z : E) (c : M)
    (hz : z ∈ frontier (range I)) {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    ContDiffAt ℝ 1 (density e g z c) t := by
  have h := ((contMDiffAt_metricCoeff e g c _ (physicalPoint_mem_source e z c ht) 1 1).comp t
    (contMDiffAt_physicalPoint e z c hz ht)).contDiffAt
  exact h.sqrt (ne_of_gt (metricCoeff_diag_pos e g c _ (physicalPoint_mem_source e z c ht) 1))

theorem exists_density_bounds (z : E) (c : M)
    (hz : z ∈ frontier (range I)) {S : Set ℝ}
    (hS : IsCompact S) (hSD : S ⊆ parameterDomain e z c) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ t ∈ S, a ≤ density e g z c t ∧ density e g z c t ≤ b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, by norm_num, le_rfl, by simp⟩
  have hc : ContinuousOn (density e g z c) S := fun t ht ↦
    (contDiffAt_density e g z c hz (hSD ht)).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn hne hc
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn hne hc
  exact ⟨density e g z c u, density e g z c v, density_pos e g z c (hSD hu),
    hmin hv, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩

/-- The boundary tangent changes by the derivative of the actual parameter
transition, at the same physical point and before any metric is introduced. -/
theorem axis_transition (z w : E) (c d : M)
    (hz : z ∈ frontier (range I)) (hw : w ∈ frontier (range I))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    axis («I» := I) (halfSpaceBasis e) c 1 (physicalPoint e z c t) =
      deriv (transition e z w c d) t •
        axis («I» := I) (halfSpaceBasis e) d 1 (physicalPoint e z c t) := by
  have hP := (contMDiffAt_physicalPoint e z c hz ht.1).mdifferentiableAt (by simp)
  have hC := mdifferentiableAt_extChartAt («I» := I) ht.2
  have he : (extChartAt I d ∘ physicalPoint e z c) =ᶠ[𝓝 t]
      linePoint e w ∘ transition e z w c d := by
    filter_upwards [(isOpen_overlap e z c d hz).mem_nhds ht] with s hs
    have h := physicalPoint_coordinates e w d (transition_mem_overlap e z w c d hz hw hs).1
    rwa [physicalPoint_transition e z w c d hz hw hs] at h
  have hL : HasDerivAt (linePoint e w) (halfSpaceBasis e 1) (transition e z w c d t) := by
    change HasDerivAt (fun s : ℝ ↦ w + s • halfSpaceBasis e 1) _ _
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (transition e z w c d t)).smul_const (halfSpaceBasis e 1)).const_add w
  have hT := ((contDiffAt_transition e z w c d hz ht).differentiableAt (by simp)).hasDerivAt
  have hD : mfderiv I 𝓘(ℝ, E) (extChartAt I d) (physicalPoint e z c t)
      (axis («I» := I) (halfSpaceBasis e) c 1 (physicalPoint e z c t)) =
        deriv (transition e z w c d) t • halfSpaceBasis e 1 := by
    rw [← FullChartBoundaryLength.mfderiv_physicalPoint_one e z c hz ht.1,
      ← ContinuousLinearMap.comp_apply, ← mfderiv_comp t hC hP,
      mfderiv_eq_fderiv, he.fderiv_eq]
    exact (hL.scomp t hT).deriv
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt ht.2] at hD
  have h := congrArg ((trivializationAt E (TangentSpace I) d).symmL ℝ
    (physicalPoint e z c t)) hD
  have h' := ((trivializationAt E (TangentSpace I) d).symmL_continuousLinearMapAt
    (R := ℝ) ht.2 (axis («I» := I) (halfSpaceBasis e) c 1 (physicalPoint e z c t))).symm.trans h
  simpa only [map_smul, axis] using h'

/-- The intrinsic length has the absolute-Jacobian law on genuine chart overlaps. -/
theorem density_transition (z w : E) (c d : M)
    (hz : z ∈ frontier (range I)) (hw : w ∈ frontier (range I))
    {t : ℝ} (ht : t ∈ overlap e z c d) :
    density e g z c t = |deriv (transition e z w c d) t| *
      density e g w d (transition e z w c d t) := by
  have haxis := axis_transition e z w c d hz hw ht
  unfold density metricCoeff
  rw [physicalPoint_transition e z w c d hz hw ht, haxis]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Altering the metric away from the boundary leaves its boundary length unchanged. -/
theorem density_eq_of_boundary_metric_eq
    (g' : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p))
    (hgg' : ∀ p ∈ (I).boundary M, g.inner p = g'.inner p)
    (z : E) (c : M) (hz : z ∈ frontier (range I))
    {t : ℝ} (ht : t ∈ parameterDomain e z c) :
    density e g z c t = density e g' z c t := by
  unfold density metricCoeff
  rw [hgg' _ (physicalPoint_isBoundaryPoint e z c hz ht)]

/-- For an induced metric this is exactly the already used weighted-track density. -/
theorem density_pullback (F : ImmersionCoordinates.C2Immersion (M := M) I)
    (z : E) (c : M) (t : ℝ) :
    density e (ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F) z c t =
      FullChartBoundaryLength.density e z c F t := by
  unfold density metricCoeff FullChartBoundaryLength.density ImmersionChartConormal.metricCoeff
  rfl

end SteklovLean.RiemannianBoundaryLength

/-- info: 'SteklovLean.RiemannianBoundaryLength.density_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLength.density_transition

/-- info: 'SteklovLean.RiemannianBoundaryLength.exists_density_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLength.exists_density_bounds

/-- info: 'SteklovLean.RiemannianBoundaryLength.density_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryLength.density_pullback
