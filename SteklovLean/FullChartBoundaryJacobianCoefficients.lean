module

public import SteklovLean.FullChartPlaneTransitionBounds
public import SteklovLean.FullChartBoundaryTransitionBounds

@[expose] public section

/-!
# Full covector Jacobian coefficients on the physical boundary

All four coefficients come from the derivative of the actual two-dimensional
chart transition within the closed half-plane. Their boundary restrictions
are C¹. A cutoff supported inside the genuine overlap gives global Lipschitz
coefficients for the H¹/² covector pullback.
-/

noncomputable section

open Manifold Set Function Filter
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartBoundaryJacobianCoefficients

open FullChartBoundaryTransition FullChartBoundaryPullbackApprox FullChartPlaneTransitionBounds
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen

private theorem contDiff_boundaryPoint : ContDiff ℝ 1 boundaryPoint := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 0
  · simpa [boundaryPoint, hi] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)))
  · simpa [boundaryPoint, hi, Function.id_def] using (contDiff_id : ContDiff ℝ 1 (fun t : ℝ ↦ t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (z w : E) (c d : M)
  (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))

/-- The literal (input i, output k) coefficient of the full physical
coordinate derivative, including the normal direction. -/
def coefficient (i k : Fin 2) (t : ℝ) : ℝ :=
  (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint t)
    (coordinateAxis i)) k

include hz in
/-- One-sided smoothness of the full transition yields C¹ regularity of
every boundary Jacobian coefficient along the actual boundary parameter. -/
theorem contDiffAt_coefficient {t : ℝ} (ht : t ∈ overlap e z c d) (i k : Fin 2) :
    ContDiffAt ℝ 1 (coefficient e z w c d i k) t := by
  have hbp : boundaryPoint t ∈ upperHalfPlane := by simp [upperHalfPlane, boundaryPoint]
  have hD : ContDiffWithinAt ℝ 1 (fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane)
      upperHalfPlane (boundaryPoint t) :=
    (contDiffWithinAt_planeTransition e z w c d hz
      ((boundary_mem_planeOverlap_iff e z c d t).mpr ht)).fderivWithin_right uniqueDiffOn_upper
      (by norm_num) hbp
  have hJ : ContDiffAt ℝ 1
      (fun s ↦ fderivWithin ℝ (planeTransition e z w c d) upperHalfPlane (boundaryPoint s)) t :=
    hD.comp t contDiff_boundaryPoint.contDiffAt
      (fun s _ ↦ by simp [upperHalfPlane, boundaryPoint])
  exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) k).contDiffAt.comp t (hJ.clm_apply contDiffAt_const)

include hz in
/-- Multiplying by a C¹ cutoff supported in the overlap removes invalid
chart readings on a neighbourhood of every point outside that overlap. -/
theorem contDiff_cutoff_coefficient {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχU : tsupport χ ⊆ overlap e z c d) (i k : Fin 2) :
    ContDiff ℝ 1 (fun t ↦ χ t * coefficient e z w c d i k t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ overlap e z c d
  · exact hχ.contDiffAt.mul (contDiffAt_coefficient e z w c d hz ht i k)
  · have hzero : χ =ᶠ[𝓝 t] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun H ↦ ht (hχU H))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with s hs
    simp only [hs, Pi.zero_apply, zero_mul]

include hz in
/-- Compact geometry derives the global Lipschitz constant for each of
the four localized full-Jacobian coefficients. -/
theorem exists_lipschitz_cutoff_coefficient {K : Set ℝ} (hK : IsCompact K)
    (hKU : K ⊆ overlap e z c d) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχK : tsupport χ ⊆ K) (i k : Fin 2) :
    ∃ L : ℝ≥0, LipschitzWith L (fun t ↦ χ t * coefficient e z w c d i k t) := by
  have hc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχK
  exact ContDiff.lipschitzWith_of_hasCompactSupport (hc.mul_right (f' := coefficient e z w c d i k))
    (contDiff_cutoff_coefficient e z w c d hz hχ (hχK.trans hKU) i k) (by decide)

end SteklovLean.FullChartBoundaryJacobianCoefficients

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryJacobianCoefficients.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJacobianCoefficients.coefficient

/-- info: 'SteklovLean.FullChartBoundaryJacobianCoefficients.contDiffAt_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJacobianCoefficients.contDiffAt_coefficient

/-- info: 'SteklovLean.FullChartBoundaryJacobianCoefficients.contDiff_cutoff_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJacobianCoefficients.contDiff_cutoff_coefficient

/-- info: 'SteklovLean.FullChartBoundaryJacobianCoefficients.exists_lipschitz_cutoff_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryJacobianCoefficients.exists_lipschitz_cutoff_coefficient

end AxiomCheck
