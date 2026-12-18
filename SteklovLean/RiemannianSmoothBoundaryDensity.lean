module

public import SteklovLean.RiemannianSmoothConormal
public import SteklovLean.RiemannianBoundaryLengthMeasure
public import SteklovLean.SmoothMetricEnergyMeasure

@[expose] public section

/-! # Full smoothness of the actual intrinsic boundary length density

The canonical length density is the square root of the actual metric's
tangential coefficient. Strict geometric positivity preserves every order.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Bundle Manifold Set Module Filter Function
open scoped ContDiff Manifold Topology
namespace SteklovLean.RiemannianSmoothBoundaryDensity
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open SmoothMetricEnergyMeasure RiemannianBoundaryLength
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [T2Space X]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
  [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- The SAME C1 density used by canonical physical ds is actually infinity
smooth when the supplied intrinsic metric is infinity smooth. -/
theorem contDiffOn_density
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p)) (z : EuclideanSpace ℝ (Fin 2)) (c : X)
    (hz : z ∈ frontier (range I)) :
    ContDiffOn ℝ ∞ (density e (metricOne e g) z c) (parameterDomain e z c) := by
  let g1 := metricOne e g
  letI : RiemannianBundle (fun p : X ↦ TangentSpace I p) := ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) := ⟨g1.inner,g1.contMDiff.continuous,fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p) := ⟨g.inner,g.contMDiff,fun _ _ _ ↦ rfl⟩
  intro t ht
  let τ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace I) c
  have hG : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (metricCoeff e g1 c 1 1)
      (physicalPoint e z c t) :=
    RiemannianGradient.contMDiffAt_gram_of_contMDiff_frame τ (halfSpaceBasis e) I 1 1
      (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n:=∞)
        (physicalPoint_mem_source e z c ht) 1)
      (RiemannianGradient.contMDiffAt_frame_of_mem τ (halfSpaceBasis e) I (n:=∞)
        (physicalPoint_mem_source e z c ht) 1)
  have hLine := (hG.comp t (contMDiffAt_physicalPoint_smooth e z c hz ht)).contDiffAt
  have hPos := metricCoeff_diag_pos e g1 c (physicalPoint e z c t)
    (physicalPoint_mem_source e z c ht) 1
  have hSmooth := hLine.sqrt (ne_of_gt hPos)
  exact hSmooth.contDiffWithinAt

/-- Division by the genuine source length density retains full smoothness
on its actual valid boundary parameter domain. -/
theorem contDiffOn_inverse_density
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p)) (z : EuclideanSpace ℝ (Fin 2)) (c : X)
    (hz : z ∈ frontier (range I)) :
    ContDiffOn ℝ ∞ (fun t ↦ (density e (metricOne e g) z c t)⁻¹)
      (parameterDomain e z c) :=
  (contDiffOn_density e g z c hz).inv
    (fun t ht ↦ (density_pos e (metricOne e g) z c ht).ne')

/-- Normalizing a joint source/output kernel by the actual source density
and a genuine smooth source weight preserves joint infinity smoothness. -/
theorem contDiffOn_weighted_normalized_kernel
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p)) (z : EuclideanSpace ℝ (Fin 2)) (c : X)
    (hz : z ∈ frontier (range I)) {D : Set ℝ} (K : ℝ × ℝ → ℝ)
    (hK : ContDiffOn ℝ ∞ K ((univ : Set ℝ) ×ˢ D))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦
      χ q.1*K q/(density e (metricOne e g) z c q.1))
      (parameterDomain e z c ×ˢ D) := by
  have hsub : parameterDomain e z c ×ˢ D ⊆ (univ : Set ℝ) ×ˢ D :=
    fun _ h ↦ ⟨mem_univ _,h.2⟩
  have hf : ContDiffOn ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) (parameterDomain e z c ×ˢ D) :=
    contDiff_fst.contDiffOn
  have hρ := (contDiffOn_inverse_density e g z c hz).comp hf
    (fun _ h ↦ h.1)
  have h := ((hχ.comp contDiff_fst).contDiffOn.mul (hK.mono hsub)).mul hρ
  simpa only [Function.comp_def,div_eq_mul_inv] using h
/-- Actual compact source support inside the chart makes the normalized kernel
smooth across all chart endpoints, for every output coordinate in its open domain. -/
theorem contDiffOn_zeroExtended_normalized_kernel
    (g : ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : X ↦ TangentSpace I p)) (z : EuclideanSpace ℝ (Fin 2)) (c : X)
    (hz : z ∈ frontier (range I)) {D : Set ℝ} (hD : IsOpen D)
    (K : ℝ × ℝ → ℝ) (hK : ContDiffOn ℝ ∞ K ((univ : Set ℝ) ×ˢ D))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ ⊆ parameterDomain e z c) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (parameterDomain e z c).indicator
      (fun s ↦ χ s*K (s,q.2)/density e (metricOne e g) z c s) q.1)
      ((univ : Set ℝ) ×ˢ D) := by
  have hnorm := contDiffOn_weighted_normalized_kernel e g z c hz K hK χ hχ
  intro q hq
  by_cases hs : q.1 ∈ parameterDomain e z c
  · have hloc := (hnorm q ⟨hs,hq.2⟩).contDiffAt
      (((isOpen_parameterDomain e z c hz).prod hD).mem_nhds ⟨hs,hq.2⟩)
    have heq : (fun r : ℝ × ℝ ↦ (parameterDomain e z c).indicator
        (fun s ↦ χ s*K (s,r.2)/density e (metricOne e g) z c s) r.1)=ᶠ[𝓝 q]
        (fun r ↦ χ r.1*K r/density e (metricOne e g) z c r.1) := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        ((isOpen_parameterDomain e z c hz).mem_nhds hs)] with r hr
      have hrD : r.1 ∈ parameterDomain e z c := hr
      change (parameterDomain e z c).indicator
        (fun s ↦ χ s*K (s,r.2)/density e (metricOne e g) z c s) r.1=_
      rw [indicator_of_mem hrD]
    exact (hloc.congr_of_eventuallyEq heq).contDiffWithinAt
  · have hn : q.1 ∉ tsupport χ := fun h ↦ hs (hχS h)
    have he : ∀ᶠ r : ℝ × ℝ in 𝓝 q,χ r.1=0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      continuous_fst.continuousAt
    apply ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [he] with r hr
    have hr0 : χ r.1=0 := hr
    by_cases ht : r.1 ∈ parameterDomain e z c
    · simp only [indicator_of_mem ht,hr0,zero_mul,zero_div]
    · exact indicator_of_notMem ht _

end SteklovLean.RiemannianSmoothBoundaryDensity

/-- info: 'SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_density
/-- info: 'SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_inverse_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_inverse_density
/-- info: 'SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_weighted_normalized_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_weighted_normalized_kernel

/-- info: 'SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_zeroExtended_normalized_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianSmoothBoundaryDensity.contDiffOn_zeroExtended_normalized_kernel
