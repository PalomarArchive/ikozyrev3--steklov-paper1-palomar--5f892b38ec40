module

public import SteklovLean.ConformalConnectionTrace

@[expose] public section

/-! Connection and Hessian coefficients in arbitrary commuting conformal frames.
No identification of the frame with `chartAt` is required. Constructing the frame
of the original end chart, and checking its regularity and commutation, remain separate.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Module VectorField Filter
open scoped Bundle ContDiff Manifold RealInnerProductSpace Topology BigOperators

namespace SteklovLean.ConformalFrameConnection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Koszul's identity for the actual connection in three commuting directions. -/
theorem koszul
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt I I.tangent (T% Y) p)
    (hZ : MDifferentiableAt I I.tangent (T% Z) p)
    (hXY : mlieBracket I X Y p = 0)
    (hXZ : mlieBracket I X Z p = 0)
    (hYZ : mlieBracket I Y Z p = 0) :
    2 * inner ℝ (cov Y p (X p)) (Z p) =
      mvfderiv I (fun q ↦ inner ℝ (Y q) (Z q)) p (X p) +
      mvfderiv I (fun q ↦ inner ℝ (X q) (Z q)) p (Y p) -
      mvfderiv I (fun q ↦ inner ℝ (X q) (Y q)) p (Z p) := by
  have hxy := (cov.torsion_eq_zero_iff.mp ht) hX hY
  have hxz := (cov.torsion_eq_zero_iff.mp ht) hX hZ
  have hyz := (cov.torsion_eq_zero_iff.mp ht) hY hZ
  rw [hXY, sub_eq_zero] at hxy
  rw [hXZ, sub_eq_zero] at hxz
  rw [hYZ, sub_eq_zero] at hyz
  unfold TangentContorsion.TangentMetricCompatible at hcov
  rw [CovariantDerivative.isMetricCompatible_iff] at hcov
  have h1 := hcov hX hY hZ
  have h2 := hcov hY hX hZ
  have h3 := hcov hZ hX hY
  dsimp only at h1 h2 h3
  rw [← hxy] at h2
  rw [← hxz, ← hyz] at h3
  simp only [real_inner_comm] at h1 h2 h3 ⊢
  linarith

omit [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)] in
/-- Actual connection coefficients in a conformal frame; derivatives of the Gram
matrix follow from neighborhood conformality, rather than being supplied. -/
theorem coefficient
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X : Fin 2 → ∀ p : M, TangentSpace I p) (p : M)
    (hX : ∀ i, MDifferentiableAt I I.tangent (T% (X i)) p)
    (hc : ∀ i j, mlieBracket I (X i) (X j) p = 0)
    (lam : M → ℝ)
    (hconf : ∀ᶠ q in 𝓝 p, ∀ i j, inner ℝ (X i q) (X j q) =
      if i = j then lam q else 0)
    (b : Basis (Fin 2) ℝ (TangentSpace I p)) (hb : ∀ i, b i = X i p)
    (i j k : Fin 2) :
    2 * lam p * b.repr (cov (X j) p (X i p)) k =
      (if j = k then mvfderiv I lam p (X i p) else 0) +
      (if i = k then mvfderiv I lam p (X j p) else 0) -
      (if i = j then mvfderiv I lam p (X k p) else 0) := by
  let : FiniteDimensional ℝ (TangentSpace I p) := Module.Finite.of_basis b
  have hd (a c d : Fin 2) :
      mvfderiv I (fun q ↦ inner ℝ (X c q) (X d q)) p (X a p) =
        if c = d then mvfderiv I lam p (X a p) else 0 := by
    have heq : (fun q ↦ inner ℝ (X c q) (X d q)) =ᶠ[𝓝 p]
        (fun q ↦ if c = d then lam q else 0) := by
      filter_upwards [hconf] with q hq
      exact hq c d
    have he : mvfderiv I (fun q ↦ inner ℝ (X c q) (X d q)) p =
        mvfderiv I (fun q ↦ if c = d then lam q else 0) p := by
      unfold mvfderiv
      rw [heq.mfderiv_eq, heq.self_of_nhds]
      rfl
    rw [he]
    by_cases hcd : c = d <;> simp [hcd, mvfderiv_const]
  have hgram : ∀ i j, inner ℝ (b i) (b j) = if i = j then lam p else 0 := by
    intro i j
    simpa only [hb] using hconf.self_of_nhds i j
  have h := koszul I cov hcov ht (X i) (X j) (X k) p
    (hX i) (hX j) (hX k) (hc i j) (hc i k) (hc j k)
  rw [hd i j k, hd j i k, hd k i j] at h
  have hi := ConformalFrameTrace.inner_eq_scaled_repr b (lam p) hgram
    (cov (X j) p (X i p)) k
  rw [hb k] at hi
  rw [real_inner_comm] at hi
  rw [hi] at h
  simpa only [mul_assoc] using h

/-- The genuine metric Hessian, with its connection correction explicitly
expressed through the conformal factor and directional derivatives. -/
theorem hessian
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (X : Fin 2 → ∀ p : M, TangentSpace I p) (p : M)
    (hX : ∀ i, MDifferentiableAt I I.tangent (T% (X i)) p)
    (hc : ∀ i j, mlieBracket I (X i) (X j) p = 0)
    (lam : M → ℝ) (hlam : lam p ≠ 0)
    (hconf : ∀ᶠ q in 𝓝 p, ∀ i j, inner ℝ (X i q) (X j q) =
      if i = j then lam q else 0)
    (b : Basis (Fin 2) ℝ (TangentSpace I p)) (hb : ∀ i, b i = X i p)
    (f : M → ℝ)
    (hg : MDifferentiableAt I I.tangent (T% (ContGrad.grad I f)) p)
    (i j : Fin 2) :
    inner ℝ (CovariantHessian.hessian I cov f p (X i p)) (X j p) =
      mvfderiv I (fun q ↦ mvfderiv I f q (X j q)) p (X i p) -
        ∑ k : Fin 2,
          (((if j = k then mvfderiv I lam p (X i p) else 0) +
            (if i = k then mvfderiv I lam p (X j p) else 0) -
            (if i = j then mvfderiv I lam p (X k p) else 0)) / (2 * lam p)) *
            mvfderiv I f p (X k p) := by
  rw [MetricHessianDirectional.inner_hessian_eq I cov hcov f (X i) (X j) p
    (hX i) (hX j) hg]
  congr 1
  conv_lhs => arg 2; rw [← b.sum_repr (cov (X j) p (X i p))]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, hb k]
  congr 1
  apply (eq_div_iff (mul_ne_zero two_ne_zero hlam)).mpr
  simpa only [mul_comm] using coefficient I cov hcov ht X p hX hc lam hconf b hb i j k

end SteklovLean.ConformalFrameConnection


/-- info: 'SteklovLean.ConformalFrameConnection.koszul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameConnection.koszul

/-- info: 'SteklovLean.ConformalFrameConnection.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameConnection.coefficient

/-- info: 'SteklovLean.ConformalFrameConnection.hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalFrameConnection.hessian
