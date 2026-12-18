module

public import SteklovLean.ConformalIntrinsicAngularCoefficient
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! A single intrinsic angular coefficient of the original normal map,
using derivatives on the entire old half-plane, and its actual local readings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalAngularCoefficientPeriodicity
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

/-- The original within-half-plane differential is invariant under an exact
angular period, by the chain rule for a translation whose differential is identity. -/
theorem mfderivWithin_periodic {C : Plane → M} {T : ℝ}
    (hper : ∀ p : Plane, C (p.1,p.2+T) = C p) {p : Plane} (hp : p.1 ≤ 0)
    (hd : MDifferentiableWithinAt 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T)) :
    mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T) =
      mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p := by
  let R : Plane → Plane := fun q => q + (0,T)
  have hRp : R p = (p.1,p.2+T) := by ext <;> simp [R]
  have hR : HasFDerivAt R (ContinuousLinearMap.id ℝ Plane) p :=
    (hasFDerivAt_id p).add_const (0,T)
  have hm : MapsTo R (Iic 0 ×ˢ (univ : Set ℝ)) (Iic 0 ×ˢ univ) := by
    intro q hq
    exact ⟨by simpa [R] using hq.1,mem_univ _⟩
  have huq : UniqueMDiffWithinAt 𝓘(ℝ,Plane) (Iic 0 ×ˢ univ) p :=
    (((uniqueDiffOn_Iic (0 : ℝ)).prod uniqueDiffOn_univ) p ⟨hp,mem_univ _⟩).uniqueMDiffWithinAt
  have hdR : mfderivWithin 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) R (Iic 0 ×ˢ univ) p =
      ContinuousLinearMap.id ℝ Plane := by
    rw [mfderivWithin_eq_mfderiv huq hR.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,hR.fderiv]
    rfl
  have hd' : MDifferentiableWithinAt 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (R p) := by
    rw [hRp]
    exact hd
  have hchain := mfderivWithin_comp p hd'
    hR.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm huq
  have he : C ∘ R = C := by
    funext q
    change C (R q) = C q
    have hRq : R q = (q.1,q.2+T) := by ext <;> simp [R]
    rw [hRq]
    exact hper q
  rw [he,hdR] at hchain
  ext v
  have hcv := DFunLike.congr_fun hchain v
  change mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v =
    mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (R p) v at hcv
  rw [hRp] at hcv
  exact hcv.symm

/-- Periodicity of the intrinsic coefficient transports the ACTUAL original
metric base point as well as the within-domain tangent vectors. -/
theorem coefficient_periodic {C : Plane → M} {T : ℝ}
    (hper : ∀ p : Plane, C (p.1,p.2+T) = C p) {p : Plane} (hp : p.1 ≤ 0)
    (hd : MDifferentiableWithinAt 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T)) :
    coefficient e C (p.1,p.2+T) = coefficient e C p := by
  have hv := mfderivWithin_periodic e hper hp hd
  have hi := congrArg (fun y : M => fun v w : E =>
    @inner ℝ (TangentSpace I y) inferInstance v w) (hper p)
  unfold coefficient
  rw [hv]
  exact congrFun (congrFun hi
    (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p (0,1)))
    (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p (0,1))

/-- Uniform smoothness of the actual periodic normal map supplies the required
within-half-plane derivative and periodicity at every point of that strip. -/
theorem coefficient_periodic_on_strip {C : Plane → M} {T r : ℝ}
    (hper : ∀ p : Plane, C (p.1,p.2+T) = C p)
    (hc : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (Ioc (-r) 0 ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioc (-r) 0) :
    Periodic (fun s => coefficient e C (t,s)) T := by
  intro s
  change coefficient e C (t,s+T) = coefficient e C (t,s)
  apply coefficient_periodic e hper (p := (t,s)) ht.2
  have hn : Ioi (-r) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t,s+T) : Plane) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht.1,mem_univ _⟩
  have hstrip : Ioc (-r) 0 ×ˢ (univ : Set ℝ) ∈
      𝓝[Iic 0 ×ˢ univ] ((t,s+T) : Plane) := by
    apply Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))
    intro q hq
    exact ⟨⟨hq.2.1,hq.1.1⟩,mem_univ _⟩
  exact ((hc (t,s+T) ⟨ht,mem_univ _⟩).mono_of_mem_nhdsWithin hstrip).mdifferentiableWithinAt (by simp)

end SteklovLean.ConformalAngularCoefficientPeriodicity

/-- info: 'SteklovLean.ConformalAngularCoefficientPeriodicity.mfderivWithin_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularCoefficientPeriodicity.mfderivWithin_periodic

/-- info: 'SteklovLean.ConformalAngularCoefficientPeriodicity.coefficient_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularCoefficientPeriodicity.coefficient_periodic

/-- info: 'SteklovLean.ConformalAngularCoefficientPeriodicity.coefficient_periodic_on_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalAngularCoefficientPeriodicity.coefficient_periodic_on_strip
