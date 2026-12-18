module

public import SteklovLean.PlanarCarlemanPhase
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! # Constructed cutoff and separation of the Carleman error

A smooth bump equals one on the inner ball and is supported in the outer
closed ball. A solution vanishing on one side of the interface makes the
cutoff error vanish there; elsewhere its nonzero values have strictly lower
phase than the center.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology

namespace SteklovLean.PlanarCarlemanCutoffGeometry
open PlanarFluxReflection (Plane)
open PlanarZeroExtensionEquation (divergence)
open PlanarDivergenceProduct (energy)
open HalfSpaceDivergenceExpansion (flux)
open PlanarCarlemanPhase (phase)

/-- The actual error from applying L to a cutoff solution. -/
def cutoffError (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (χ w : Plane → ℝ) (x : Plane) : ℝ :=
  w x * divergence A χ x + 2 * energy A χ w x

/-- A constant germ has zero divergence even for irregular coefficients. -/
theorem divergence_eq_zero_of_const_germ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    {f : Plane → ℝ} {x : Plane} {c : ℝ} (hf : f =ᶠ[𝓝 x] fun _ ↦ c) :
    divergence A f x = 0 := by
  have hflux (i : Fin 2) : flux A f i =ᶠ[𝓝 x] 0 := by
    filter_upwards [hf.eventuallyEq_nhds] with y hy
    have hd : fderiv ℝ f y = 0 := by rw [hy.fderiv_eq]; simp
    simp [flux, hd]
  unfold divergence
  apply Finset.sum_eq_zero
  intro i _
  rw [(hflux i).fderiv_eq]
  simp

theorem cutoffError_eq_zero_of_const_germ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (w : Plane → ℝ) {χ : Plane → ℝ} {x : Plane} {c : ℝ}
    (hχ : χ =ᶠ[𝓝 x] fun _ ↦ c) : cutoffError A χ w x = 0 := by
  have hd : fderiv ℝ χ x = 0 := by rw [hχ.fderiv_eq]; simp
  simp [cutoffError, divergence_eq_zero_of_const_germ A hχ, energy, hd]

theorem cutoffError_eq_zero_of_zero_germ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (χ : Plane → ℝ) {w : Plane → ℝ} {x : Plane} (hw : w =ᶠ[𝓝 x] 0) :
    cutoffError A χ w x = 0 := by
  have hd : fderiv ℝ w x = 0 := by rw [hw.fderiv_eq]; simp
  have hz : w x = 0 := hw.eq_of_nhds
  simp [cutoffError, hz, energy, flux, hd]

theorem cutoffError_eq_zero_off (A : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (χ w : Plane → ℝ) {x : Plane} (hx : x ∉ tsupport χ) : cutoffError A χ w x = 0 := by
  apply cutoffError_eq_zero_of_const_germ A w (c := 0)
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

/-- A compactly supported smooth cutoff with a quantitative error-phase gap.
Only local half-space vanishing of w is required; no PDE is needed for this
support computation. -/
theorem exists_cutoff {U : Set Plane} (hU : IsOpen U) (p : Plane) {r : ℝ} (hr : 0 < r)
    (hball : closedBall p (2 * r) ⊆ U) :
    ∃ χ : Plane → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall p (2 * r) ∧
      EqOn χ 1 (ball p r) ∧
      ∀ (A : Plane → Matrix (Fin 2) (Fin 2) ℝ) (w : Plane → ℝ),
      (∀ x ∈ U, x.1 < p.1 → w x = 0) →
      ∀ x, cutoffError A χ w x ≠ 0 → phase p x ≤ -min r (r ^ 2) := by
  let χ : ContDiffBump p := ⟨r, 2 * r, hr, by linarith⟩
  refine ⟨χ, χ.contDiff, ?_, ?_, ?_⟩
  · rw [χ.tsupport_eq]
  · intro x hx
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  intro A w hw x hx
  have hxs : x ∈ tsupport χ := by
    by_contra h
    exact hx (cutoffError_eq_zero_off A χ w h)
  have hxU : x ∈ U := hball (by simpa only [χ.tsupport_eq] using hxs)
  have hnormal : p.1 ≤ x.1 := by
    by_contra hn
    have hn' : x.1 < p.1 := lt_of_not_ge hn
    have hg : w =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen {y : Plane | y.1 < p.1} := isOpen_lt continuous_fst continuous_const
      filter_upwards [hU.mem_nhds hxU, hopen.mem_nhds hn'] with y hyU hyn
      exact hw y hyU hyn
    exact hx (cutoffError_eq_zero_of_zero_germ A χ hg)
  have hdist : r ≤ dist x p := by
    by_contra hd
    have hin : x ∈ ball p χ.rIn := lt_of_not_ge hd
    exact hx (cutoffError_eq_zero_of_const_germ A w (χ.eventuallyEq_one_of_mem_ball hin))
  exact PlanarCarlemanPhase.phase_le_on_annulus hr hnormal hdist

end SteklovLean.PlanarCarlemanCutoffGeometry

/-- info: 'SteklovLean.PlanarCarlemanCutoffGeometry.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlanarCarlemanCutoffGeometry.exists_cutoff
