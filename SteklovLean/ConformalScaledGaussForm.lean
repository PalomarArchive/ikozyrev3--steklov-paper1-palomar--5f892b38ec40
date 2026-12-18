module

public import SteklovLean.ConformalUniformGaussForm
public import SteklovLean.ConformalNormalizedWarping
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Exact original metric under constant angular scaling, including the
boundary seam via the within-half-plane chain rule. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalScaledGaussForm
open ProductHalfPlaneC1Splice ConformalExtendedMetricTensor ConformalExtendedGeodesic
open ConformalPhysicalNormalCoordinates ConformalAngularMetric ConformalRegionMetricReading
open ConformalFermiMixedVariation ConformalNormalBilinearForm
open ConformalReflectedInitialNormal ConformalSmoothBoundaryInitialData FullChartBoundaryParameter
open FullChartAffineWeakJet ConformalSourceMetricExtension ConformalPhysicalBoundaryRectangle
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M => TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

open ConformalNormalPatchData ConformalIntrinsicFermiPatch ConformalBoundaryReparameterization
open CompactOneSidedCollar
local notation "∂M" => {p : M // ModelWithCorners.IsBoundaryPoint I p}

open ConformalNormalPatchDomain

open ConformalSmoothCurveCollar

open ConformalIntrinsicAngularCoefficient Function

open ConformalAngularCoefficientPeriodicity

def angularLinear (k : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (k • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The angular scaling has differential diag(1,k) even at the old-side seam. -/
theorem angular_mfderivWithin (k : ℝ) {p : Plane} (hp : p.1 ≤ 0) (v : Plane) :
    mfderivWithin 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (fun q : Plane => (q.1,k*q.2))
      (Iic 0 ×ˢ univ) p v = (v.1,k*v.2) := by
  have hD : HasFDerivAt (fun q : Plane => (q.1,k*q.2)) (angularLinear k) p :=
    (angularLinear k).hasFDerivAt
  have huq : UniqueMDiffWithinAt 𝓘(ℝ,Plane) (Iic 0 ×ˢ univ) p :=
    (((uniqueDiffOn_Iic (0 : ℝ)).prod uniqueDiffOn_univ) p ⟨hp,mem_univ _⟩).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_mfderiv huq hD.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,hD.fderiv]
  rfl

/-- Smoothness on the strip suffices for differentiability within the whole
old half-plane at the same point; this includes time zero. -/
theorem mdifferentiableWithinAt_halfPlane {C : Plane → M} {r : ℝ}
    (hc : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (Ioc (-r) 0 ×ˢ univ))
    {p : Plane} (hp : p ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ)) :
    MDifferentiableWithinAt 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p := by
  have hn : Ioi (-r) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp.1.1,mem_univ _⟩
  have hstrip : Ioc (-r) 0 ×ˢ (univ : Set ℝ) ∈ 𝓝[Iic 0 ×ˢ univ] p := by
    apply Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))
    intro q hq
    exact ⟨⟨hq.2.1,hq.1.1⟩,mem_univ _⟩
  exact ((hc p hp).mono_of_mem_nhdsWithin hstrip).mdifferentiableWithinAt (by simp)

/-- Constant angular scaling preserves smoothness on the same old strip. -/
theorem smooth_angular_scale {C : Plane → M} {r : ℝ} (k : ℝ)
    (hc : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (Ioc (-r) 0 ×ˢ univ)) :
    ContMDiffOn 𝓘(ℝ,Plane) I ∞ (fun q : Plane => C (q.1,k*q.2))
      (Ioc (-r) 0 ×ˢ univ) :=
  hc.comp (angularLinear k).contDiff.contMDiff.contMDiffOn (fun q hq => ⟨hq.1,mem_univ _⟩)

/-- The actual normalized map has the metric with the angular Jacobian squared.
The inner product remains the original metric at the actual rescaled image. -/
theorem gauss_angular_scale {C : Plane → M} {A : Plane → ℝ} {r : ℝ} (k : ℝ)
    (hc : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (Ioc (-r) 0 ×ˢ univ))
    (hg : ∀ p ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), ∀ v w : Plane,
      inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p w) =
        v.1*w.1 + A p*v.2*w.2)
    {p : Plane} (hp : p ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ)) (v w : Plane) :
    inner ℝ
      (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => C (q.1,k*q.2)) (Iic 0 ×ˢ univ) p v)
      (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => C (q.1,k*q.2)) (Iic 0 ×ˢ univ) p w) =
      v.1*w.1 + (k^2*A (p.1,k*p.2))*v.2*w.2 := by
  have hD : HasFDerivAt (fun q : Plane => (q.1,k*q.2)) (angularLinear k) p :=
    (angularLinear k).hasFDerivAt
  have hm : MapsTo (fun q : Plane => (q.1,k*q.2))
      (Iic 0 ×ˢ (univ : Set ℝ)) (Iic 0 ×ˢ univ) := fun q hq => ⟨hq.1,mem_univ _⟩
  have hkp : (p.1,k*p.2) ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ) := ⟨hp.1,mem_univ _⟩
  have huq : UniqueMDiffWithinAt 𝓘(ℝ,Plane) (Iic 0 ×ˢ univ) p :=
    (((uniqueDiffOn_Iic (0 : ℝ)).prod uniqueDiffOn_univ) p ⟨hp.1.2,mem_univ _⟩).uniqueMDiffWithinAt
  have hd := mfderivWithin_comp p (mdifferentiableWithinAt_halfPlane e hc hkp)
    hD.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm huq
  dsimp only [Function.comp_def] at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,angular_mfderivWithin k hp.1.2]
  calc
    _ = v.1*w.1 + A (p.1,k*p.2)*(k*v.2)*(k*w.2) :=
      hg (p.1,k*p.2) hkp (v.1,k*v.2) (w.1,k*w.2)
    _ = _ := by ring

end SteklovLean.ConformalScaledGaussForm

/-- info: 'SteklovLean.ConformalScaledGaussForm.angular_mfderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalScaledGaussForm.angular_mfderivWithin

/-- info: 'SteklovLean.ConformalScaledGaussForm.gauss_angular_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalScaledGaussForm.gauss_angular_scale

/-- info: 'SteklovLean.ConformalScaledGaussForm.smooth_angular_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalScaledGaussForm.smooth_angular_scale
