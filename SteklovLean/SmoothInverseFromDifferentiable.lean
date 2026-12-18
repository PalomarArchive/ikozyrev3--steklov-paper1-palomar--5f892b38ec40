module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Smoothness of an already constructed differentiable inverse

For an open partial homeomorphism, differentiability in both directions
proves invertibility of its actual derivative. Smoothness of the forward map
therefore upgrades the same inverse, without selecting a different chart.
This is the local analytic step needed to upgrade regular-end charts.
-/
noncomputable section
open Filter
open scoped ContDiff Topology
namespace SteklovLean.SmoothInverseFromDifferentiable

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
/-- Coordinate representatives need only be inverse near their base points;
no globally bundled open partial homeomorphism is required. -/
theorem derivative_inverse_of_eventuallyEq (f : E → F) (g : F → E) {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hleft : g ∘ f =ᶠ[𝓝 x] id) (hright : f ∘ g =ᶠ[𝓝 (f x)] id) :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ F := by
  have hx : g (f x) = x := hleft.self_of_nhds
  constructor
  · exact ((hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq
      hleft.symm).unique (hasFDerivAt_id x)
  · have hf' : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
      rw [hx]
      exact hf.hasFDerivAt
    exact ((hf'.comp (f x) hg.hasFDerivAt).congr_of_eventuallyEq
      hright.symm).unique (hasFDerivAt_id (f x))

/-- Smoothness of the actual coordinate inverse follows from the two local
inverse identities. The inverse produced by Mathlib is used only to prove
regularity of `g`, not to replace the geometrically prescribed map. -/
theorem contDiffAt_inverse_of_eventuallyEq (f : E → F) (g : F → E) {x : E}
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hf : ContDiffAt ℝ n f x)
    (hdf : DifferentiableAt ℝ f x) (hdg : DifferentiableAt ℝ g (f x))
    (hleft : g ∘ f =ᶠ[𝓝 x] id) (hright : f ∘ g =ᶠ[𝓝 (f x)] id) :
    ContDiffAt ℝ n g (f x) := by
  obtain ⟨hl, hr⟩ := derivative_inverse_of_eventuallyEq f g hdf hdg hleft hright
  let L := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ f x) (fderiv ℝ g (f x)) hr hl
  have hL : (L : E →L[ℝ] F) = fderiv ℝ f x := by
    ext v
    rfl
  have hf' : HasFDerivAt f (L : E →L[ℝ] F) x := by
    rw [hL]
    exact hdf.hasFDerivAt
  have heq : g =ᶠ[𝓝 (f x)] hf.localInverse hf' hn :=
    (hf.hasStrictFDerivAt' hf' hn).localInverse_unique hleft
  exact (hf.to_localInverse hf' hn).congr_of_eventuallyEq heq

omit [CompleteSpace E] in
/-- The derivatives of an actual differentiable local inverse are inverse
continuous linear maps. No separate nonsingularity certificate is assumed. -/
theorem derivative_inverse (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) (hf : DifferentiableAt ℝ e x)
    (hg : DifferentiableAt ℝ e.symm (e x)) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have hleft : e.symm ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hright : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact e.right_inv hz
  constructor
  · have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq hleft.symm
    exact h.unique (hasFDerivAt_id x)
  · have hgf : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by
      simpa only [e.left_inv hx] using hf.hasFDerivAt
    have h := (hgf.comp (e x) hg.hasFDerivAt).congr_of_eventuallyEq hright.symm
    exact h.unique (hasFDerivAt_id (e x))

/-- A smooth forward map upgrades its already differentiable inverse to the
same regularity at the corresponding point. -/
theorem contDiffAt_symm (e : OpenPartialHomeomorph E F) {x : E}
    (hx : x ∈ e.source) {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n e x) (hdf : DifferentiableAt ℝ e x)
    (hdg : DifferentiableAt ℝ e.symm (e x)) :
    ContDiffAt ℝ n e.symm (e x) := by
  obtain ⟨hleft, hright⟩ := derivative_inverse e hx hdf hdg
  let L := ContinuousLinearEquiv.equivOfInverse'
    (fderiv ℝ e x) (fderiv ℝ e.symm (e x)) hright hleft
  have hL : (L : E →L[ℝ] F) = fderiv ℝ e x := by
    ext v
    rfl
  apply e.contDiffAt_symm (e.map_source hx) (f₀' := L)
  · simpa only [e.left_inv hx, hL] using hdf.hasFDerivAt
  · simpa only [e.left_inv hx] using hf

/-- Upgrade the same inverse on its entire open target. Differentiability
of both maps suffices; invertibility of the derivative is a conclusion. -/
theorem contDiffOn_symm (e : OpenPartialHomeomorph E F) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n e e.source)
    (hdf : DifferentiableOn ℝ e e.source)
    (hdg : DifferentiableOn ℝ e.symm e.target) :
    ContDiffOn ℝ n e.symm e.target := by
  intro y hy
  have hx := e.map_target hy
  have hfy : e (e.symm y) = y := e.right_inv hy
  have hfAt := hf.contDiffAt (e.open_source.mem_nhds hx)
  have hdfAt := (hdf _ hx).differentiableAt (e.open_source.mem_nhds hx)
  have hdgAt := (hdg _ hy).differentiableAt (e.open_target.mem_nhds hy)
  have h := contDiffAt_symm e hx hfAt hdfAt (by rwa [hfy])
  rw [hfy] at h
  exact h.contDiffWithinAt

/-- In particular, a C¹ chart with smooth forward map has a smooth inverse.
The existing C¹ chart is retained throughout the upgrade. -/
theorem contDiffOn_symm_top_of_c1 (e : OpenPartialHomeomorph E F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hg : ContDiffOn ℝ 1 e.symm e.target) :
    ContDiffOn ℝ ∞ e.symm e.target :=
  contDiffOn_symm e hf (hf.differentiableOn (by simp))
    (hg.differentiableOn (by simp))

omit [CompleteSpace E] in
/-- The reverse orientation used for end charts: a C¹ parametrization becomes
smooth when its already constructed inverse (the physical projection) is smooth. -/
theorem contDiffOn_top_of_symm_c1 [CompleteSpace F]
    (e : OpenPartialHomeomorph E F)
    (hf : ContDiffOn ℝ 1 e e.source)
    (hg : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ e e.source := by
  exact contDiffOn_symm_top_of_c1 e.symm hg hf

end SteklovLean.SmoothInverseFromDifferentiable

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.derivative_inverse_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.derivative_inverse_of_eventuallyEq

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.contDiffAt_inverse_of_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.contDiffAt_inverse_of_eventuallyEq

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.derivative_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.derivative_inverse

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.contDiffAt_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.contDiffAt_symm

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_symm

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_symm_top_of_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_symm_top_of_c1

/-- info: 'SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_top_of_symm_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothInverseFromDifferentiable.contDiffOn_top_of_symm_c1
