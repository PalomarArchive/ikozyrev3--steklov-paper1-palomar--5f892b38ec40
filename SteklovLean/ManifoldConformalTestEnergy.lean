module

public import SteklovLean.ManifoldTestPullback
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! # Actual physical test energy in a conformal coordinate chart

The metric dual is transformed by the genuine derivative of the chart. This
pointwise formula retains the original physical gradient and the literal
coordinate reading of the scalar; a measure substitution is still separate.
-/
noncomputable section
open Set Function Filter Manifold Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace SteklovLean.ManifoldConformalTestEnergy

private theorem scaled_gradient_image
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) (hs : Function.Surjective L) {c : ℝ}
    (hm : ∀ v w, inner ℝ (L v) (L w) = c * inner ℝ v w)
    (q : W →L[ℝ] ℝ) (g : V) (hg : ∀ v, inner ℝ g v = q (L v)) :
    L g = c • (InnerProductSpace.toDual ℝ W).symm q := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v, rfl⟩ := hs w
  rw [hm, hg, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]

/-- For the actual conformal chart, physical gradient energy is its positive
forward metric scale times the true coordinate derivative pairing. Both test
and scalar derivatives are obtained from the literal maps by the chain rule. -/
theorem energy_eq (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn I 𝓘(ℝ, E) 1 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target)
    {p : M} (hp : p ∈ e.source) {c : ℝ} (hc : 0 < c)
    (hm : ∀ v w : TangentSpace I p,
      inner ℝ (mvfderiv I e p v) (mvfderiv I e p w) = c * inner ℝ v w)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f e.source)
    (φ : E → ℝ) (hφ : ContDiff ℝ 1 φ) :
    mvfderiv I f p (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p) =
      c * fderiv ℝ (f ∘ e.symm) (e p)
        ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ (e p))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := mvfderiv I e p
  let : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have hinj : Function.Injective L := by
    intro v w hvw
    have h := hm (v - w) (v - w)
    change inner ℝ (L (v - w)) (L (v - w)) = _ at h
    rw [map_sub, hvw, sub_self, inner_zero_left] at h
    have hz : inner ℝ (v - w) (v - w) = 0 := (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hc)
    exact sub_eq_zero.mp ((inner_self_eq_zero).mp hz)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E from rfl)).mp hinj
  have hgrad : L (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p) =
      c • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ (e p)) := by
    apply scaled_gradient_image L hs hm
    intro v
    rw [← ContGrad.mvfderiv_eq_inner_grad, ManifoldTestPullback.mvfderiv_pullback e φ he hφ hp]
    rfl
  have hcoord : ContDiffAt ℝ 1 (f ∘ e.symm) (e p) :=
    ((hf.comp hi (fun _ hx ↦ e.map_target hx)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).contDiffAt
  have heq : f =ᶠ[𝓝 p] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp only [Function.comp_apply, e.left_inv hq]
  have hd := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  unfold mvfderiv
  rw [hd, mfderiv_comp p (hcoord.differentiableAt one_ne_zero).mdifferentiableAt
    ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv]
  change fderiv ℝ (f ∘ e.symm) (e p)
    (L (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p)) = _
  rw [hgrad, map_smul, smul_eq_mul]

/-- The same conformal-gradient identity for a chart whose Euclidean target
is a different finite-dimensional real inner-product space of the same
dimension as the manifold model.  This is needed, for example, when the
surface model is `EuclideanSpace ℝ (Fin 2)` but a puncture chart is written
literally with target `ℂ`. -/
theorem energy_eq_of_finrank_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {p : M}
    (hfin : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ W)
    (e : OpenPartialHomeomorph M W)
    (he : ContMDiffOn I 𝓘(ℝ, W) 1 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, W) I 1 e.symm e.target)
    (hp : p ∈ e.source) {c : ℝ} (hc : 0 < c)
    (hm : ∀ v w : TangentSpace I p,
      inner ℝ (mvfderiv I e p v) (mvfderiv I e p w) = c * inner ℝ v w)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f e.source)
    (φ : W → ℝ) (hφ : ContDiff ℝ 1 φ) :
    mvfderiv I f p (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p) =
      c * fderiv ℝ (f ∘ e.symm) (e p)
        ((InnerProductSpace.toDual ℝ W).symm (fderiv ℝ φ (e p))) := by
  let : CompleteSpace W := FiniteDimensional.complete ℝ W
  let L := mvfderiv I e p
  let : FiniteDimensional ℝ (TangentSpace I p) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  have hinj : Function.Injective L := by
    intro v w hvw
    have h := hm (v - w) (v - w)
    change inner ℝ (L (v - w)) (L (v - w)) = _ at h
    rw [map_sub, hvw, sub_self, inner_zero_left] at h
    have hz : inner ℝ (v - w) (v - w) = 0 :=
      (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hc)
    exact sub_eq_zero.mp ((inner_self_eq_zero).mp hz)
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  have hgrad : L (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p) =
      c • (InnerProductSpace.toDual ℝ W).symm (fderiv ℝ φ (e p)) := by
    apply scaled_gradient_image L hs hm
    intro v
    rw [← ContGrad.mvfderiv_eq_inner_grad,
      ManifoldTestPullback.mvfderiv_pullback_general e φ he hφ hp]
    rfl
  have hcoord : ContDiffAt ℝ 1 (f ∘ e.symm) (e p) :=
    ((hf.comp hi (fun _ hx ↦ e.map_target hx)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).contDiffAt
  have heq : f =ᶠ[𝓝 p] (f ∘ e.symm) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    simp only [Function.comp_apply, e.left_inv hq]
  have hd := heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  unfold mvfderiv
  rw [hd, mfderiv_comp p
    (hcoord.differentiableAt one_ne_zero).mdifferentiableAt
    ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt one_ne_zero),
    mfderiv_eq_fderiv]
  change fderiv ℝ (f ∘ e.symm) (e p)
    (L (ContGrad.grad I (ManifoldTestPullback.pullback e φ) p)) = _
  rw [hgrad, map_smul, smul_eq_mul]

end SteklovLean.ManifoldConformalTestEnergy

/-- info: 'SteklovLean.ManifoldConformalTestEnergy.energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldConformalTestEnergy.energy_eq

/-- info: 'SteklovLean.ManifoldConformalTestEnergy.energy_eq_of_finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ManifoldConformalTestEnergy.energy_eq_of_finrank_eq
