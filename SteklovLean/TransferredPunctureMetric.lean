module

public import SteklovLean.PhysicalOriginalChartTransfer
public import SteklovLean.SmoothRiemannianMetricPullback

@[expose] public section

/-! Exact inverse parametrizations and metric tensors under an unchanged inclusion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Manifold Bundle
open scoped ContDiff Topology
namespace SteklovLean.TransferredPunctureMetric
variable {E H M E' H' Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace Z] (J : ModelWithCorners ℝ E' H') [ChartedSpace H' Z]
  [IsManifold J ∞ Z]
  (j : M → Z) (p : OpenPartialHomeomorph M ℂ) (P : OpenPartialHomeomorph Z ℂ)
  (hs : P.source = j '' p.source) (ht : P.target = p.target)
  (hr : ∀ x ∈ p.source, P (j x) = p x)

include hs ht hr in
/-- Equality on the actual open target, without imposing any off-domain values. -/
theorem inverse_reading {z : ℂ} (hz : z ∈ P.target) : P.symm z = j (p.symm z) := by
  have hz' : z ∈ p.target := ht ▸ hz
  have hx := p.mapsTo_symm hz'
  have hj : j (p.symm z) ∈ P.source := hs ▸ ⟨p.symm z, hx, rfl⟩
  have he : P (j (p.symm z)) = z := (hr _ hx).trans (p.right_inv hz')
  exact (congrArg P.symm he.symm).trans (P.left_inv hj)

include hs ht hr in
/-- Smoothness of the transported inverse comes from the actual smooth inclusion. -/
theorem inverse_smooth (hj : ContMDiff I J ∞ j)
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p.symm p.target) :
    ContMDiffOn 𝓘(ℝ, ℂ) J ∞ P.symm P.target := by
  apply ((hj.comp_contMDiffOn hp).mono (fun z hz => ht ▸ hz)).congr
  intro z hz
  exact inverse_reading j p P hs ht hr hz

include hs hr in
/-- A genuine smooth local inverse to the inclusion transfers forward smoothness. -/
theorem forward_smooth (hinj : Function.Injective j)
    (hp : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ p p.source)
    (hlocal : ∀ x ∈ p.source, ∃ u : Z → M,
      ContMDiffAt J I ∞ u (j x) ∧ u (j x) = x ∧
      ∀ᶠ z in 𝓝 (j x), j (u z) = z) :
    ContMDiffOn J 𝓘(ℝ, ℂ) ∞ P P.source := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := hs ▸ hz
  obtain ⟨u, hu, hux, hju⟩ := hlocal x hx
  have hpux : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ p (u (j x)) := by
    rw [hux]
    exact hp.contMDiffAt (p.open_source.mem_nhds hx)
  have he : P =ᶠ[𝓝 (j x)] p ∘ u := by
    filter_upwards [P.open_source.mem_nhds (hs ▸ ⟨x, hx, rfl⟩), hju] with y hy hiy
    obtain ⟨v, hv, hvey⟩ := hs ▸ hy
    have huv : u y = v := hinj (hiy.trans hvey.symm)
    change P y = p (u y)
    rw [huv, ← hvey, hr v hv]
  exact ((hpux.comp _ hu).congr_of_eventuallyEq he).contMDiffWithinAt

open SmoothRiemannianMetricPullback
include hs ht hr in
/-- A metric-preserving inclusion preserves the entire inverse-coordinate tensor.
In particular an original conformal factor stays exactly the same. -/
theorem coordinate_tensor
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (G : ContMDiffRiemannianMetric J ∞ E' (TangentSpace J : Z → Type _))
    (hj : ContMDiff I J ∞ j)
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p.symm p.target)
    (hmetric : ∀ x, metricPullbackInner G j x = g.inner x)
    {z : ℂ} (hz : z ∈ P.target) :
    metricPullbackInner (I := 𝓘(ℝ, ℂ)) G P.symm z =
      metricPullbackInner (I := 𝓘(ℝ, ℂ)) g p.symm z := by
  have he : P.symm =ᶠ[𝓝 z] j ∘ p.symm := by
    filter_upwards [P.open_target.mem_nhds hz] with w hw
    exact inverse_reading j p P hs ht hr hw
  have hpz := hp.contMDiffAt (p.open_target.mem_nhds (ht ▸ hz))
  have hd := mfderiv_comp z (hj.contMDiffAt.mdifferentiableAt (by simp))
    (hpz.mdifferentiableAt (by simp))
  have hd' : mfderiv 𝓘(ℝ, ℂ) J P.symm z =
      (mfderiv I J j (p.symm z)).comp (mfderiv 𝓘(ℝ, ℂ) I p.symm z) :=
    he.mfderiv_eq.trans hd
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [metricPullbackInner_apply, metricPullbackInner_apply]
  erw [hd', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hez := inverse_reading j p P hs ht hr hz
  erw [hez]
  simpa only [metricPullbackInner_apply, ContinuousLinearMap.comp_apply] using
    congrArg (fun b => b (mfderiv 𝓘(ℝ, ℂ) I p.symm z v)
    (mfderiv 𝓘(ℝ, ℂ) I p.symm z w)) (hmetric (p.symm z))
end SteklovLean.TransferredPunctureMetric
