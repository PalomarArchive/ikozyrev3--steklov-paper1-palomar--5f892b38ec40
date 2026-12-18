module

public import SteklovLean.ChartConformalLaplacian
public import SteklovLean.HigherOrderPuncturePrincipalParts

@[expose] public section

/-!
# The conformal-Laplacian fact F1 in the paper's convention

`ChartConformalLaplacian` proves the geometric coordinate calculation using
the inverse coordinate metric factor.  The paper writes an end metric as
`g = μ |dζ|²`.  This module converts between the two conventions and obtains
the literal formula

`Δ_g f = μ⁻¹ Δ_flat (f ∘ ζ⁻¹)`.

It also applies the zero-set form to every arbitrary-order puncture principal
part constructed in `HigherOrderPuncturePrincipalParts`.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

open Bundle Manifold Module Filter InnerProductSpace
open scoped Bundle ContDiff Manifold Topology RealInnerProductSpace Laplacian

namespace SteklovLean.ConformalPaperF1

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Literal two-dimensional formula in the convention `g = μ |dζ|²`.
The metric premise says exactly that coordinate vectors have Euclidean inner
product `μ⁻¹` times their intrinsic inner product. -/
theorem laplacian_eq_inv_mul_flat
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, G) I 2 e.symm e.target)
    (mu : M → ℝ) (hmu : ∀ q ∈ e.source, 0 < mu q)
    (hm : ∀ q ∈ e.source, ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I e q v) (mvfderiv I e q w) =
        (mu q)⁻¹ * inner ℝ v w)
    (b : OrthonormalBasis (Fin 2) ℝ G) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f e.source)
    {p : M} (hp : p ∈ e.source) :
    CovariantHessian.laplacian I cov f p =
      (mu p)⁻¹ * (Δ (f ∘ e.symm)) (e p) := by
  have hs := ChartConformalLaplacian.scaled_laplacian I cov hcov ht e he hi
    (fun q ↦ (mu q)⁻¹) (fun q hq ↦ inv_ne_zero (hmu q hq).ne') hm b f hf hp
  rw [inv_inv] at hs
  rw [inv_mul_eq_div]
  apply (eq_div_iff (hmu p hp).ne').2
  simpa only [mul_comm] using hs

/-- Consequently intrinsic harmonicity is equivalent to flat harmonicity in
the conformal coordinate. -/
theorem laplacian_eq_zero_iff_flat
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (e : OpenPartialHomeomorph M G)
    (he : ContMDiffOn I 𝓘(ℝ, G) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, G) I 2 e.symm e.target)
    (mu : M → ℝ) (hmu : ∀ q ∈ e.source, 0 < mu q)
    (hm : ∀ q ∈ e.source, ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I e q v) (mvfderiv I e q w) =
        (mu q)⁻¹ * inner ℝ v w)
    (b : OrthonormalBasis (Fin 2) ℝ G) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f e.source)
    {p : M} (hp : p ∈ e.source) :
    CovariantHessian.laplacian I cov f p = 0 ↔
      (Δ (f ∘ e.symm)) (e p) = 0 := by
  rw [laplacian_eq_inv_mul_flat I cov hcov ht e he hi mu hmu hm b f hf hp,
    mul_eq_zero]
  exact or_iff_right (inv_ne_zero (hmu p hp).ne')

end SteklovLean.ConformalPaperF1

namespace SteklovLean.ConformalPaperF1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]

/-- Every paper principal part, at every retained order, is intrinsically
harmonic in a conformal puncture chart.  `hpull` is the literal statement
that the manifold function reads as that principal part in the chart. -/
theorem principalPart_intrinsic_laplacian_eq_zero
    (cov : CovariantDerivative I E (fun p : M ↦ TangentSpace I p))
    (hcov : TangentContorsion.TangentMetricCompatible cov) (ht : cov.torsion = 0)
    (e : OpenPartialHomeomorph M ℂ)
    (he : ContMDiffOn I 𝓘(ℝ, ℂ) 2 e e.source)
    (hi : ContMDiffOn 𝓘(ℝ, ℂ) I 2 e.symm e.target)
    (mu : M → ℝ) (hmu : ∀ q ∈ e.source, 0 < mu q)
    (hm : ∀ q ∈ e.source, ∀ v w : TangentSpace I q,
      inner ℝ (mvfderiv I e q v) (mvfderiv I e q w) =
        (mu q)⁻¹ * inner ℝ v w)
    (b : OrthonormalBasis (Fin 2) ℝ ℂ) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f e.source)
    (N : ℕ) (c : Fin (2 * N + 1) → ℝ)
    {p : M} (hp : p ∈ e.source) (hep : e p ≠ 0)
    (hpull : f ∘ e.symm =ᶠ[𝓝 (e p)]
      HigherOrderPuncturePrincipalParts.principalPart N c) :
    CovariantHessian.laplacian I cov f p = 0 := by
  apply (laplacian_eq_zero_iff_flat I cov hcov ht e he hi mu hmu hm b f hf hp).2
  have hprincipal :=
    HigherOrderPuncturePrincipalParts.harmonicAt_principalPart N c hep
  have hcongr := laplacian_congr_nhds hpull
  exact (hcongr.eq_of_nhds).trans hprincipal.2.eq_of_nhds

end SteklovLean.ConformalPaperF1

section AxiomCheck

open SteklovLean.ConformalPaperF1

/-- info: 'SteklovLean.ConformalPaperF1.laplacian_eq_inv_mul_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms laplacian_eq_inv_mul_flat

/-- info: 'SteklovLean.ConformalPaperF1.principalPart_intrinsic_laplacian_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principalPart_intrinsic_laplacian_eq_zero

end AxiomCheck
