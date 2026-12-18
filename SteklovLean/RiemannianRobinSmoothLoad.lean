module

public import SteklovLean.RiemannianRobinBoundaryLocalization
public import SteklovLean.BoundaryLineLipschitzDifference

@[expose] public section

noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology NNReal
namespace SteklovLean.RiemannianRobinSmoothLoad
open FullChartBoundaryParameter FullChartBoundaryTransition
open RiemannianBoundaryLength
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The literal density-weighted load selected by the physical Robin
localization is globally C1 and compactly supported on the line. The density
and physical chart are only used inside their genuine domain; off the
retained cutoff support the SAME product is locally zero. -/
theorem regular (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (c : M) (z : E)
    (hz : z ∈ frontier (range I)) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ∩ range I ⊆ K) (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ, ℝ) 1 ρ) :
    let r := fun t ↦ density e g z c t * (ψ (linePoint e z t) * ρ (physicalPoint e z c t))
    ContDiff ℝ 1 r ∧ HasCompactSupport r := by
  intro r
  obtain ⟨S, hS, hSD, hsS⟩ :=
    FullChartRobinBoundaryLocalization.exists_parameter_carrier e c z hz hK hKT ψ hs
  let χ := fun t ↦ ψ (linePoint e z t)
  have hc : HasCompactSupport χ := hS.of_isClosed_subset (isClosed_tsupport χ) hsS
  have hsupp : tsupport r ⊆ tsupport χ :=
    tsupport_mul_subset_right.trans tsupport_mul_subset_left
  refine ⟨?_, hc.of_isClosed_subset (isClosed_tsupport r) hsupp⟩
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ tsupport χ
  · have htD : t ∈ parameterDomain e z c := hSD (hsS ht)
    have hχ : ContDiffAt ℝ 1 χ t :=
      ((hψ.of_le (by simp)).comp ((contDiff_linePoint e z).of_le (by simp))).contDiffAt
    have hp : ContDiffAt ℝ 1 (fun s ↦ ρ (physicalPoint e z c s)) t :=
      (hρ.contMDiffAt.comp t ((contMDiffAt_physicalPoint_smooth e z c hz htD).of_le (by simp))).contDiffAt
    exact (contDiffAt_density e g z c hz htD).mul (hχ.mul hp)
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
    change density e g z c s * (χ s * ρ (physicalPoint e z c s)) = 0
    simp only [hs, Pi.zero_apply, zero_mul, mul_zero]

/-- The true localized weighted load has a global Lipschitz constant,
derived from a C1 physical load and the retained geometric cutoff. -/
theorem exists_lipschitz (g : ContMDiffRiemannianMetric I 1 E (fun p : M ↦ TangentSpace I p)) (c : M) (z : E)
    (hz : z ∈ frontier (range I)) {K : Set E} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt I c).target) (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ∩ range I ⊆ K) (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ, ℝ) 1 ρ) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun t ↦ density e g z c t * (ψ (linePoint e z t) * ρ (physicalPoint e z c t))) := by
  have h := regular e g c z hz hK hKT ψ hψ hs ρ hρ
  exact ContDiff.lipschitzWith_of_hasCompactSupport h.2 h.1 (by decide)

end SteklovLean.RiemannianRobinSmoothLoad

/-- info: 'SteklovLean.RiemannianRobinSmoothLoad.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinSmoothLoad.regular

/-- info: 'SteklovLean.RiemannianRobinSmoothLoad.exists_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianRobinSmoothLoad.exists_lipschitz
