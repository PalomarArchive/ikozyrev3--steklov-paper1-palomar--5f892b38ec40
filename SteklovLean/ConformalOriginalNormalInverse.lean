module

public import SteklovLean.ConformalPhysicalNeighborhood

@[expose] public section

/-! Explicit inverse normal coordinates on the original manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff
namespace SteklovLean.ConformalOriginalNormalInverse
open ProductHalfPlaneC1Splice FullChartAffineWeakJet ConformalSourceMetricExtension
open ConformalPhysicalNeighborhood
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

theorem reflectedCoordinates_smooth : ContDiff ℝ ∞ (reflectedCoordinates e z) := by
  unfold reflectedCoordinates
  fun_prop

theorem coordinates_reflectedPoint (p : Plane) :
    reflectedCoordinates e z (reflectedPoint b z p) = p := by
  ext <;> simp [reflectedCoordinates, reflectedPoint, map_add, map_sub, map_smul,
    halfSpaceBasis_image]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : M) (φ : OpenPartialHomeomorph Plane Plane)

def sourceInverse (q : M) : Plane :=
  φ.symm (reflectedCoordinates e z (extChartAt I c q))

theorem sourceInverse_forward {p : Plane} (hp : p ∈ φ.source)
    (htarget : reflectedPoint b z (φ p) ∈ (extChartAt I c).target) :
    sourceInverse e z c φ ((extChartAt I c).symm (reflectedPoint b z (φ p))) = p := by
  unfold sourceInverse
  rw [(extChartAt I c).right_inv htarget, coordinates_reflectedPoint, φ.left_inv hp]

theorem forward_sourceInverse {q : M} (hq : q ∈ (extChartAt I c).source)
    (htarget : reflectedCoordinates e z (extChartAt I c q) ∈ φ.target) :
    (extChartAt I c).symm (reflectedPoint b z (φ (sourceInverse e z c φ q))) = q := by
  unfold sourceInverse
  rw [φ.right_inv htarget, reflectedPoint_coordinates, (extChartAt I c).left_inv hq]

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

/-- Smoothness of the explicit inverse on any part of the actual source chart
whose reflected coordinates lie in the constructed normal-chart target. -/
theorem sourceInverse_smooth {S : Set M}
    (hS : S ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (htarget : MapsTo (fun q => reflectedCoordinates e z (extChartAt I c q)) S φ.target)
    (hi : ContDiffOn ℝ ∞ φ.symm φ.target) :
    ContMDiffOn I 𝓘(ℝ, Plane) ∞ (sourceInverse e z c φ) S := by
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I c) S :=
    contMDiffOn_extChartAt.mono hS
  have hr : ContMDiffOn I 𝓘(ℝ, Plane) ∞
      (fun q => reflectedCoordinates e z (extChartAt I c q)) S :=
    (reflectedCoordinates_smooth e z).contMDiff.comp_contMDiffOn hc
  exact hi.contMDiffOn.comp hr htarget

/-- In particular the inverse is smooth on the entire image of any retained
normal-coordinate domain, including its old boundary seam. -/
theorem sourceInverse_smooth_on_image {T : Set Plane}
    (hsrc : T ⊆ φ.source)
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    (hi : ContDiffOn ℝ ∞ φ.symm φ.target) :
    ContMDiffOn I 𝓘(ℝ, Plane) ∞ (sourceInverse e z c φ)
      ((fun p => (extChartAt I c).symm (reflectedPoint b z (φ p))) '' T) := by
  apply sourceInverse_smooth e z c φ _ _ hi
  · rintro q ⟨p, hp, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I c).map_target (htarget hp)
  · rintro q ⟨p, hp, rfl⟩
    change reflectedCoordinates e z
      (extChartAt I c ((extChartAt I c).symm (reflectedPoint b z (φ p)))) ∈ φ.target
    have ht : reflectedPoint b z (φ p) ∈ (extChartAt I c).target := htarget hp
    rw [(extChartAt I c).right_inv ht, coordinates_reflectedPoint]
    exact φ.map_source (hsrc hp)

/-- The explicit inverse takes the physical image back into the same parameter
set, rather than merely into an unspecified normal-chart source. -/
theorem sourceInverse_mapsTo_image {T : Set Plane}
    (hsrc : T ⊆ φ.source)
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target) :
    MapsTo (sourceInverse e z c φ)
      ((fun p => (extChartAt I c).symm (reflectedPoint b z (φ p))) '' T) T := by
  rintro q ⟨p, hp, rfl⟩
  rwa [sourceInverse_forward e z c φ (hsrc hp) (htarget hp)]

end SteklovLean.ConformalOriginalNormalInverse

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.reflectedCoordinates_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.reflectedCoordinates_smooth

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.coordinates_reflectedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.coordinates_reflectedPoint

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.sourceInverse_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.sourceInverse_forward

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.forward_sourceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.forward_sourceInverse

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.sourceInverse_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.sourceInverse_smooth

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.sourceInverse_smooth_on_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.sourceInverse_smooth_on_image

/-- info: 'SteklovLean.ConformalOriginalNormalInverse.sourceInverse_mapsTo_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalInverse.sourceInverse_mapsTo_image
