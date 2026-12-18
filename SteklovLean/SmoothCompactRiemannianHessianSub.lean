module

public import SteklovLean.SmoothCompactRiemannianHessianSupportNorm

@[expose] public section

/-!
# Linearity of canonical smooth intrinsic-Hessian carriers

Canonical carriers for the installed intrinsic Levi--Civita connection commute
with subtraction and addition.  No immersion is present in the statements.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.SmoothCompactRiemannianHessianSub

open GenuineWeakW22 InvariantWeakW22
open SmoothCompactRiemannianHessianFields

set_option autoImplicit false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  (mu : Measure E) [mu.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

/-- The lowered intrinsic Hessian commutes with subtraction of smooth scalars. -/
theorem intrinsicHessianField_sub {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (p : M) :
    intrinsicHessianField I (f - g) p =
      intrinsicHessianField I f p - intrinsicHessianField I g p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [intrinsicHessianField_apply, ContinuousLinearMap.sub_apply]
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
  have hadd : CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
      (f + -g) p =
      CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I) f p +
        CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I) (-g) p := by
    exact CovariantHessian.hessian_add I _ hfmd
      (hg.neg.mdifferentiable (by norm_num)) hdf hdgneg p
  have hneg : CovariantHessian.hessian I (RiemannianLeviCivita.connection (M := M) I)
      (-g) p = -CovariantHessian.hessian I
        (RiemannianLeviCivita.connection (M := M) I) g p := by
    have hs := CovariantHessian.hessian_smul I
      (RiemannianLeviCivita.connection (M := M) I) (-1 : ℝ) hgmd hdg p
    simpa only [neg_one_smul] using hs
  rw [hadd, hneg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    inner_add_left, inner_neg_left, sub_eq_add_neg]

/-- The lowered intrinsic Hessian commutes with addition of smooth scalars. -/
theorem intrinsicHessianField_add {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g) (p : M) :
    intrinsicHessianField I (f + g) p =
      intrinsicHessianField I f p + intrinsicHessianField I g p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simp only [intrinsicHessianField_apply, ContinuousLinearMap.add_apply]
  have hfmd : MDifferentiable I 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by norm_num)
  have hgmd : MDifferentiable I 𝓘(ℝ, ℝ) g := hg.mdifferentiable (by norm_num)
  have hdf : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I f)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hf).mdifferentiableAt
      one_ne_zero
  have hdg : ∀ x, MDiffAt (T% (SteklovLean.ContGrad.grad I g)) x :=
    fun x ↦ (SteklovLean.ContGrad.contMDiff_grad_of_contMDiff_two I hg).mdifferentiableAt
      one_ne_zero
  rw [CovariantHessian.hessian_add I _ hfmd hgmd hdf hdg p]
  exact inner_add_left _ _ _

/-- Canonical smooth compact intrinsic carriers preserve subtraction exactly. -/
theorem ofSmoothCompact_sub (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc -
        ofSmoothCompact I mu b rho delta hE hrho hpos A g hg hgc =
      ofSmoothCompact I mu b rho delta hE hrho hpos A (f - g)
        (hf.sub hg) (hfc.sub hgc) := by
  apply Subtype.ext
  apply Subtype.ext
  apply WeakW22Raw.ext
  · rfl
  · funext p
    change mvfderiv I f p - mvfderiv I g p = mvfderiv I (f - g) p
    exact (mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)).symm
  · funext p
    change intrinsicHessianField I f p - intrinsicHessianField I g p =
      intrinsicHessianField I (f - g) p
    exact (intrinsicHessianField_sub I hf hg p).symm
  · funext n i p
    change mvfderiv I f p _ - mvfderiv I g p _ = mvfderiv I (f - g) p _
    rw [mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)]
    rfl
  · funext n i j p
    change (intrinsicHessianField I f p _ _ +
        WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k)))
          (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))) -
        (intrinsicHessianField I g p _ _ +
          WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I g p (chartFrameFib I (A.centres n) p (b k)))
            (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))) =
      intrinsicHessianField I (f - g) p _ _ +
        WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I (f - g) p (chartFrameFib I (A.centres n) p (b k)))
          (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))
    rw [intrinsicHessianField_sub I hf hg p]
    have hd := mvfderiv_sub (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)
    rw [hd]
    simp only [ContinuousLinearMap.sub_apply]
    have hb : WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k)) -
            mvfderiv I g p (chartFrameFib I (A.centres n) p (b k))) =
        WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k))) -
          WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I g p (chartFrameFib I (A.centres n) p (b k))) := by
      ext v
      simp [WeakCotangentTransition.basisCovector_apply]
      ring
    rw [hb]
    simp only [ContinuousLinearMap.sub_apply]
    ring
  · funext n i j p
    change intrinsicHessianField I f p _ _ - intrinsicHessianField I g p _ _ =
      intrinsicHessianField I (f - g) p _ _
    rw [intrinsicHessianField_sub I hf hg p]
    rfl

/-- Canonical smooth compact intrinsic carriers preserve addition exactly. -/
theorem ofSmoothCompact_add (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc +
        ofSmoothCompact I mu b rho delta hE hrho hpos A g hg hgc =
      ofSmoothCompact I mu b rho delta hE hrho hpos A (f + g)
        (hf.add hg) (hfc.add hgc) := by
  apply Subtype.ext
  apply Subtype.ext
  apply WeakW22Raw.ext
  · rfl
  · funext p
    change mvfderiv I f p + mvfderiv I g p = mvfderiv I (f + g) p
    exact (mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)).symm
  · funext p
    change intrinsicHessianField I f p + intrinsicHessianField I g p =
      intrinsicHessianField I (f + g) p
    exact (intrinsicHessianField_add I hf hg p).symm
  · funext n i p
    change mvfderiv I f p _ + mvfderiv I g p _ = mvfderiv I (f + g) p _
    rw [mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)]
    rfl
  · funext n i j p
    change (intrinsicHessianField I f p _ _ +
        WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k)))
          (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))) +
        (intrinsicHessianField I g p _ _ +
          WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I g p (chartFrameFib I (A.centres n) p (b k)))
            (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))) =
      intrinsicHessianField I (f + g) p _ _ +
        WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I (f + g) p (chartFrameFib I (A.centres n) p (b k)))
          (RiemannianChartHessian.coefficients I (A.centres n) p (b i) (b j))
    rw [intrinsicHessianField_add I hf hg p]
    have hd := mvfderiv_add (hf.mdifferentiable (by norm_num) p)
      (hg.mdifferentiable (by norm_num) p)
    rw [hd]
    simp only [ContinuousLinearMap.add_apply]
    have hb : WeakCotangentTransition.basisCovector b
          (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k)) +
            mvfderiv I g p (chartFrameFib I (A.centres n) p (b k))) =
        WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I f p (chartFrameFib I (A.centres n) p (b k))) +
          WeakCotangentTransition.basisCovector b
            (fun k ↦ mvfderiv I g p (chartFrameFib I (A.centres n) p (b k))) := by
      ext v
      simp [WeakCotangentTransition.basisCovector_apply]
      ring
    rw [hb]
    simp only [ContinuousLinearMap.add_apply]
    ring
  · funext n i j p
    change intrinsicHessianField I f p _ _ + intrinsicHessianField I g p _ _ =
      intrinsicHessianField I (f + g) p _ _
    rw [intrinsicHessianField_add I hf hg p]
    rfl

/-- The canonical carrier depends only on its scalar field; regularity and
support witnesses are proof-irrelevant. -/
theorem ofSmoothCompact_congr (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ, ℝ) 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) (hfg : f = g) :
    ofSmoothCompact I mu b rho delta hE hrho hpos A f hf hfc =
      ofSmoothCompact I mu b rho delta hE hrho hpos A g hg hgc := by
  subst g
  rfl

/-- The canonical smooth compact intrinsic carrier of zero is zero. -/
theorem ofSmoothCompact_zero (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I) :
    ofSmoothCompact I mu b rho delta hE hrho hpos A (0 : M → ℝ)
      contMDiff_zero HasCompactSupport.zero = 0 := by
  let z := ofSmoothCompact I mu b rho delta hE hrho hpos A (0 : M → ℝ)
    contMDiff_zero HasCompactSupport.zero
  have hz := ofSmoothCompact_add I mu b rho delta hE hrho hpos A
    (0 : M → ℝ) 0 contMDiff_zero contMDiff_zero
      HasCompactSupport.zero HasCompactSupport.zero
  have hfun : (0 : M → ℝ) + 0 = 0 := by
    funext p
    exact zero_add 0
  have heq := ofSmoothCompact_congr I mu b rho delta hE hrho hpos A
    ((0 : M → ℝ) + 0) 0 (contMDiff_zero.add contMDiff_zero) contMDiff_zero
      (HasCompactSupport.zero.add HasCompactSupport.zero) HasCompactSupport.zero hfun
  have hzz : z + z = z := hz.trans heq
  exact add_eq_right.mp hzz

/-- Canonical smooth compact intrinsic carriers preserve every finite sum. -/
theorem ofSmoothCompact_finset_sum {ι : Type*} [DecidableEq ι]
    (rho : M → ℝ) (delta : ℝ)
    (hE : Module.finrank ℝ E = 2) (hrho : Continuous rho) (hpos : ∀ p, 0 < rho p)
    (A : WeakW22Atlas (M := M) I)
    (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 2 (f i))
    (hfc : ∀ i, HasCompactSupport (f i))
    (hsum : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun p ↦ ∑ i ∈ s, f i p))
    (hsumc : HasCompactSupport (fun p ↦ ∑ i ∈ s, f i p)) :
    (∑ i ∈ s, ofSmoothCompact I mu b rho delta hE hrho hpos A
      (f i) (hf i) (hfc i)) =
      ofSmoothCompact I mu b rho delta hE hrho hpos A
        (fun p ↦ ∑ i ∈ s, f i p) hsum hsumc := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      have hz := ofSmoothCompact_zero I mu b rho delta hE hrho hpos A
      have hfun : (0 : M → ℝ) = fun _ ↦ 0 := by rfl
      have heq := ofSmoothCompact_congr I mu b rho delta hE hrho hpos A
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
      have hadd := ofSmoothCompact_add I mu b rho delta hE hrho hpos A
        (f a) fs (hf a) hfs (hfc a) hfsc
      have hfun : f a + fs = fun p ↦ ∑ i ∈ insert a s, f i p := by
        funext p
        simp only [Pi.add_apply, fs, Finset.sum_insert ha]
      have heq := ofSmoothCompact_congr I mu b rho delta hE hrho hpos A
        (f a + fs) (fun p ↦ ∑ i ∈ insert a s, f i p)
        ((hf a).add hfs) hsum ((hfc a).add hfsc) hsumc hfun
      exact hadd.trans heq

#print axioms intrinsicHessianField_sub
#print axioms intrinsicHessianField_add
#print axioms ofSmoothCompact_sub
#print axioms ofSmoothCompact_add
#print axioms ofSmoothCompact_congr
#print axioms ofSmoothCompact_zero
#print axioms ofSmoothCompact_finset_sum

end SteklovLean.SmoothCompactRiemannianHessianSub
