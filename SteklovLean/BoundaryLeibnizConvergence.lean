module

public import SteklovLean.CompactAffineL2Convergence
public import SteklovLean.L2SumConvergence
public import SteklovLean.FullChartBoundaryPullbackApprox

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal ContDiff Manifold
namespace SteklovLean.BoundaryLeibnizConvergence
open AffineHaarWeakTransport
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  (L : E ≃L[ℝ] F) (a : F)

/-- Both Leibniz terms converge after localization and affine Haar transport.
The derivative coefficient is supported in the same buffer as the cutoff. -/
theorem on_region {K : Set E} (hK : IsCompact K) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (v : E) {S : Set F} (hS : MeasurableSet S)
    (hsupport : ∀ y ∈ S, (affine L a).symm y ∈ tsupport ψ → (affine L a).symm y ∈ K)
    {f d : ℕ → E → ℝ} {g h : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (hd : ∀ n, MemLp (d n) 2 (μ.restrict K)) (hh : MemLp h 2 (μ.restrict K))
    (htf : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ d n x - h x) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    let q := (affine L a).symm
    let D := fun x ↦ fderiv ℝ ψ x v
    MemLp (fun y ↦ ψ (q y) * h (q y) + D (q y) * g (q y)) 2 (ν.restrict S) ∧
    (∀ n, MemLp (fun y ↦ ψ (q y) * d n (q y) + D (q y) * f n (q y)) 2 (ν.restrict S)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦
      (ψ (q y) * d n (q y) + D (q y) * f n (q y)) -
      (ψ (q y) * h (q y) + D (q y) * g (q y))) 2 (ν.restrict S)).toReal) atTop (𝓝 0) := by
  intro q D
  have hψS : ∀ y ∈ S, ψ (q y) ≠ 0 → q y ∈ K :=
    fun y hy hn ↦ hsupport y hy (subset_tsupport ψ hn)
  have hDS : ∀ y ∈ S, D (q y) ≠ 0 → q y ∈ K := by
    intro y hy hn
    exact hsupport y hy ((tsupport_fderiv_apply_subset ℝ v) (subset_tsupport D hn))
  obtain ⟨h1, hn1, ht1⟩ := CompactAffineL2Convergence.raw_on μ ν L a hK ψ hψ.continuous hS hψS hd hh htd
  obtain ⟨h2, hn2, ht2⟩ := CompactAffineL2Convergence.raw_on μ ν L a hK D
    (EuclideanClosable.contDiff_fderiv_apply hψ v).continuous hS hDS hf hg htf
  exact ⟨h1.add h2, fun n ↦ (hn1 n).add (hn2 n),
    L2SumConvergence.tendsto (ν.restrict S) hn1 h1 hn2 h2 ht1 ht2⟩

open FullChartAffineWeakJet HalfSpaceW22Extension HalfSpaceW22SeamClosure

/-- The complete first Leibniz expression converges in the actual centered
half-plane coordinates. The cutoff support condition is geometric. -/
theorem halfPlane (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
    {K : Set E} (hK : IsCompact K) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 2)
    (hsupport : tsupport ψ ∩ Set.range ((𝓡∂ 2).transContinuousLinearEquiv e) ⊆ K)
    (hz : z ∈ frontier (Set.range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {f d : ℕ → E → ℝ} {g h : E → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (μ.restrict K)) (hg : MemLp g 2 (μ.restrict K))
    (hd : ∀ n, MemLp (d n) 2 (μ.restrict K)) (hh : MemLp h 2 (μ.restrict K))
    (htf : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 (μ.restrict K)).toReal) atTop (𝓝 0))
    (htd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ d n x - h x) 2 (μ.restrict K)).toReal) atTop (𝓝 0)) :
    let q := (affine (coordinateFrame e) (-coordinateFrame e z)).symm
    let D := fun x ↦ fderiv ℝ ψ x (halfSpaceBasis e i)
    MemLp (fun y ↦ ψ (q y) * h (q y) + D (q y) * g (q y)) 2 (volume.restrict upperHalfPlane) ∧
    (∀ n, MemLp (fun y ↦ ψ (q y) * d n (q y) + D (q y) * f n (q y)) 2 (volume.restrict upperHalfPlane)) ∧
    Tendsto (fun n ↦ (eLpNorm (fun y ↦
      (ψ (q y) * d n (q y) + D (q y) * f n (q y)) -
      (ψ (q y) * h (q y) + D (q y) * g (q y))) 2 (volume.restrict upperHalfPlane)).toReal) atTop (𝓝 0) := by
  apply on_region μ (volume : Measure CoordinatePlane) (coordinateFrame e) (-coordinateFrame e z)
    hK ψ hψ (halfSpaceBasis e i) measurableSet_upperHalfPlane _ hf hg hd hh htf htd
  intro y hy hys
  exact hsupport ⟨hys, FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy⟩

end SteklovLean.BoundaryLeibnizConvergence

/-- info: 'SteklovLean.BoundaryLeibnizConvergence.on_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLeibnizConvergence.on_region

/-- info: 'SteklovLean.BoundaryLeibnizConvergence.halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryLeibnizConvergence.halfPlane
