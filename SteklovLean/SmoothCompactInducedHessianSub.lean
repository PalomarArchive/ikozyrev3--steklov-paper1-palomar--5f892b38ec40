module

public import SteklovLean.SmoothCompactInducedHessianSupportNorm

@[expose] public section

/-!
# Linearity of canonical smooth induced-Hessian carriers

Canonical carriers commute with subtraction.  This identifies the carrier difference used by the
physical graph norm with the chart push of the Euclidean difference.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.SmoothCompactInducedHessianSub

open GenuineWeakW22 InvariantWeakW22 LeviCompatibleWeakW22 ImmersionCoordinates
open SmoothCompactInducedHessianFields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- A fixed full-chart push is linear under subtraction. -/
theorem chartPush_sub (c : M) (u w : E → ℝ) :
    ChartPush.chartPush I c u - ChartPush.chartPush I c w =
      ChartPush.chartPush I c (u - w) := by
  funext p
  simp only [ChartPush.chartPush_def, Function.comp_apply, Pi.sub_apply]
  split <;> simp

/-- A fixed full-chart push is linear under addition. -/
theorem chartPush_add (c : M) (u w : E → ℝ) :
    ChartPush.chartPush I c u + ChartPush.chartPush I c w =
      ChartPush.chartPush I c (u + w) := by
  funext p
  simp only [ChartPush.chartPush_def, Function.comp_apply, Pi.add_apply]
  split <;> simp

/-- The genuine induced covariant Hessian, with its output index lowered, commutes with
subtraction of smooth scalars. -/
theorem inducedHessianField_sub
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (F : C2Immersion (M := M) I) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (p : M) :
    inducedHessianField I F (f - g) p =
      inducedHessianField I F f p - inducedHessianField I F g p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [inducedHessianField_apply, ContinuousLinearMap.sub_apply]
  have hfmd : MDifferentiable I 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by norm_num)
  have hgmd : MDifferentiable I 𝓘(ℝ, ℝ) g := hg.mdifferentiable (by norm_num)
  have hdf : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I f)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt
      one_ne_zero
  have hdg : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I g)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hg).mdifferentiableAt
      one_ne_zero
  have hdgneg : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I (-g))) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hg.neg).mdifferentiableAt
      one_ne_zero
  rw [sub_eq_add_neg]
  have hadd : CovariantHessian.hessian I (ImmersionLeviCivita.inducedLeviConnection F)
      (f + -g) p =
      CovariantHessian.hessian I (ImmersionLeviCivita.inducedLeviConnection F) f p +
        CovariantHessian.hessian I (ImmersionLeviCivita.inducedLeviConnection F) (-g) p := by
    exact CovariantHessian.hessian_add I _ hfmd
      (hg.neg.mdifferentiable (by norm_num)) hdf hdgneg p
  have hneg : CovariantHessian.hessian I
      (ImmersionLeviCivita.inducedLeviConnection F) (-g) p =
      -CovariantHessian.hessian I (ImmersionLeviCivita.inducedLeviConnection F) g p := by
    have hs := CovariantHessian.hessian_smul I
      (ImmersionLeviCivita.inducedLeviConnection F) (-1 : ℝ) hgmd hdg p
    simpa only [neg_one_smul] using hs
  rw [hadd, hneg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    inner_add_left, inner_neg_left, sub_eq_add_neg]

/-- The genuine induced covariant Hessian, with its output index lowered, commutes with
addition of smooth scalars. -/
theorem inducedHessianField_add
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
    (F : C2Immersion (M := M) I) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (p : M) :
    inducedHessianField I F (f + g) p =
      inducedHessianField I F f p + inducedHessianField I F g p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [inducedHessianField_apply, ContinuousLinearMap.add_apply]
  have hfmd : MDifferentiable I 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by norm_num)
  have hgmd : MDifferentiable I 𝓘(ℝ, ℝ) g := hg.mdifferentiable (by norm_num)
  have hdf : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I f)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt
      one_ne_zero
  have hdg : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I g)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hg).mdifferentiableAt
      one_ne_zero
  rw [CovariantHessian.hessian_add I _ hfmd hgmd hdf hdg p]
  simp only [ContinuousLinearMap.add_apply, inner_add_left]

/-- Canonical smooth compact compatible carriers preserve subtraction exactly. -/
theorem ofSmoothCompact_sub (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfc -
        ofSmoothCompact I b μ rho delta hE hrho hpos F A g hg hgc =
      ofSmoothCompact I b μ rho delta hE hrho hpos F A (f - g)
        (hf.sub hg) (hfc.sub hgc) := by
  intro metric instMetric instContinuous
  set_option linter.style.haveILetI false in
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  apply Subtype.ext
  apply Subtype.ext
  apply WeakW22Raw.ext
  · rfl
  · funext p
    change mvfderiv I f p - mvfderiv I g p = mvfderiv I (f - g) p
    exact (mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)).symm
  · funext p
    change inducedHessianField I F f p - inducedHessianField I F g p =
      inducedHessianField I F (f - g) p
    exact (inducedHessianField_sub I F hf hg p).symm
  · funext n i p
    change mvfderiv I f p _ - mvfderiv I g p _ = mvfderiv I (f - g) p _
    rw [mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)]
    rfl
  · funext n i j p
    change (inducedHessianField I F f p _ _ + mvfderiv I f p _) -
        (inducedHessianField I F g p _ _ + mvfderiv I g p _) =
      inducedHessianField I F (f - g) p _ _ + mvfderiv I (f - g) p _
    rw [inducedHessianField_sub I F hf hg p]
    have hd := mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)
    rw [hd]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  · funext n i j p
    change inducedHessianField I F f p _ _ - inducedHessianField I F g p _ _ =
      inducedHessianField I F (f - g) p _ _
    rw [inducedHessianField_sub I F hf hg p]
    rfl

/-- Canonical smooth compact compatible carriers preserve addition exactly. -/
theorem ofSmoothCompact_add (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfc +
        ofSmoothCompact I b μ rho delta hE hrho hpos F A g hg hgc =
      ofSmoothCompact I b μ rho delta hE hrho hpos F A (f + g)
        (hf.add hg) (hfc.add hgc) := by
  intro metric instMetric instContinuous
  set_option linter.style.haveILetI false in
  letI : IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p) :=
    ⟨metric.inner, metric.contMDiff, fun _ _ _ ↦ rfl⟩
  apply Subtype.ext
  apply Subtype.ext
  apply WeakW22Raw.ext
  · rfl
  · funext p
    change mvfderiv I f p + mvfderiv I g p = mvfderiv I (f + g) p
    exact (mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)).symm
  · funext p
    change inducedHessianField I F f p + inducedHessianField I F g p =
      inducedHessianField I F (f + g) p
    exact (inducedHessianField_add I F hf hg p).symm
  · funext n i p
    change mvfderiv I f p _ + mvfderiv I g p _ = mvfderiv I (f + g) p _
    rw [mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)]
    rfl
  · funext n i j p
    change (inducedHessianField I F f p _ _ + mvfderiv I f p _) +
        (inducedHessianField I F g p _ _ + mvfderiv I g p _) =
      inducedHessianField I F (f + g) p _ _ + mvfderiv I (f + g) p _
    rw [inducedHessianField_add I F hf hg p]
    have hd := mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)
    rw [hd]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · funext n i j p
    change inducedHessianField I F f p _ _ + inducedHessianField I F g p _ _ =
      inducedHessianField I F (f + g) p _ _
    rw [inducedHessianField_add I F hf hg p]
    rfl

/-- The canonical carrier is independent of the chosen smoothness and compact-support proof, and
respects equality of its scalar representative. -/
theorem ofSmoothCompact_congr (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hfg : f = g) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ofSmoothCompact I b μ rho delta hE hrho hpos F A f hf hfc =
      ofSmoothCompact I b μ rho delta hE hrho hpos F A g hg hgc := by
  subst g
  rfl

/-- The canonical smooth compact compatible carrier of the zero scalar is zero. -/
theorem ofSmoothCompact_zero (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    ofSmoothCompact I b μ rho delta hE hrho hpos F A (0 : M → ℝ)
      contMDiff_zero HasCompactSupport.zero = 0 := by
  dsimp only
  let z := ofSmoothCompact I b μ rho delta hE hrho hpos F A (0 : M → ℝ)
    contMDiff_zero HasCompactSupport.zero
  have hz := ofSmoothCompact_add I μ b rho delta hE hrho hpos F A
    (0 : M → ℝ) 0 contMDiff_zero contMDiff_zero
      HasCompactSupport.zero HasCompactSupport.zero
  have hfun : (0 : M → ℝ) + 0 = 0 := by
    funext p
    exact zero_add 0
  have heq := ofSmoothCompact_congr I μ b rho delta hE hrho hpos F A
    ((0 : M → ℝ) + 0) 0 (contMDiff_zero.add contMDiff_zero) contMDiff_zero
      (HasCompactSupport.zero.add HasCompactSupport.zero) HasCompactSupport.zero hfun
  have hzz : z + z = z := by
    exact hz.trans heq
  exact add_eq_right.mp hzz

/-- Canonical smooth compact compatible carriers preserve every finite sum exactly. -/
theorem ofSmoothCompact_finset_sum {ι : Type*} [DecidableEq ι]
    (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (F : C2Immersion (M := M) I) (A : WeakW22Atlas (M := M) I)
    (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 2 (f i))
    (hfc : ∀ i, HasCompactSupport (f i))
    (hsum : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ ∑ i ∈ s, f i p))
    (hsumc : HasCompactSupport (fun p ↦ ∑ i ∈ s, f i p)) :
    let metric := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
    let : RiemannianBundle (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
      ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    (∑ i ∈ s, ofSmoothCompact I b μ rho delta hE hrho hpos F A
      (f i) (hf i) (hfc i)) =
      ofSmoothCompact I b μ rho delta hE hrho hpos F A
        (fun p ↦ ∑ i ∈ s, f i p) hsum hsumc := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      have hz := ofSmoothCompact_zero I μ b rho delta hE hrho hpos F A
      have hfun : (0 : M → ℝ) = fun _ ↦ 0 := by rfl
      have heq := ofSmoothCompact_congr I μ b rho delta hE hrho hpos F A
        (0 : M → ℝ) (fun p ↦ ∑ i ∈ (∅ : Finset ι), f i p)
        contMDiff_zero hsum HasCompactSupport.zero hsumc hfun
      exact hz.symm.trans heq
  | @insert a s ha ih =>
      let fs : M → ℝ := fun p ↦ ∑ i ∈ s, f i p
      have hfs : ContMDiff I 𝓘(ℝ, ℝ) 2 fs := by
        dsimp only [fs]
        apply ContMDiff.sum
        intro i hi
        exact hf i
      have hfsc : HasCompactSupport fs := by
        dsimp only [fs]
        have H := HasCompactSupport.finset_sum (s := s) (f := f)
          (fun i _ ↦ hfc i)
        have heq : (∑ i ∈ s, f i) = fs := by
          funext p
          simp only [Finset.sum_apply, fs]
        change HasCompactSupport fs
        rw [← heq]
        exact H
      have hi := ih hfs hfsc
      rw [Finset.sum_insert ha, hi]
      have hadd := ofSmoothCompact_add I μ b rho delta hE hrho hpos F A
        (f a) fs (hf a) hfs (hfc a) hfsc
      have hfun : f a + fs = fun p ↦ ∑ i ∈ insert a s, f i p := by
        funext p
        simp only [Pi.add_apply, fs, Finset.sum_insert ha]
      have heq := ofSmoothCompact_congr I μ b rho delta hE hrho hpos F A
        (f a + fs) (fun p ↦ ∑ i ∈ insert a s, f i p)
        ((hf a).add hfs) hsum ((hfc a).add hfsc) hsumc hfun
      exact hadd.trans heq

end SteklovLean.SmoothCompactInducedHessianSub

section AxiomCheck

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_zero

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_finset_sum

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.chartPush_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.chartPush_add

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.inducedHessianField_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.inducedHessianField_add

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_add

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.chartPush_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.chartPush_sub

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.inducedHessianField_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.inducedHessianField_sub

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_sub

/-- info: 'SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SmoothCompactInducedHessianSub.ofSmoothCompact_congr

end AxiomCheck
