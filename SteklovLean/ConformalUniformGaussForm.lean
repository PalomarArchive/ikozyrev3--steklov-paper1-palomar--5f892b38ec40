module

public import SteklovLean.ConformalAngularCoefficientPeriodicity
public import SteklovLean.PeriodicCollarProperty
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
namespace SteklovLean.ConformalUniformGaussForm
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

/-- The original Gauss form, expressed using the one intrinsic coefficient. -/
def GaussAt (C : Plane → M) (p : Plane) : Prop := ∀ v w : Plane,
  inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v)
    (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p w) =
    v.1*w.1 + coefficient e C p*v.2*w.2

/-- Exact map periodicity transports the full original bilinear metric form. -/
theorem gaussAt_periodic_iff {C : Plane → M} {T : ℝ}
    (hper : ∀ p : Plane, C (p.1,p.2+T) = C p) {p : Plane} (hp : p.1 ≤ 0)
    (hd : MDifferentiableWithinAt 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T)) :
    GaussAt e C (p.1,p.2+T) ↔ GaussAt e C p := by
  have hv := mfderivWithin_periodic e hper hp hd
  have ha := coefficient_periodic e hper hp hd
  have hi := congrArg (fun y : M => fun v w : E =>
    @inner ℝ (TangentSpace I y) inferInstance v w) (hper p)
  have hm (v w : Plane) :
      inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T) v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T) w) =
      inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p w) := by
    rw [hv]
    exact congrFun (congrFun hi
      (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v))
      (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p w)
  constructor
  · intro h v w
    have hh := h v w
    rw [hm,ha] at hh
    exact hh
  · intro h v w
    change inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T) v)
      (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) (p.1,p.2+T) w) = _
    rw [hm,ha]
    exact h v w

/-- Local original Gauss formulas become one full-strip formula for the SAME
periodic map and intrinsic coefficient, including the boundary seam. -/
theorem exists_uniform_gauss_strip {C : Plane → M} {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hper : ∀ p : Plane, C (p.1,p.2+T) = C p)
    (hc : ContMDiffOn 𝓘(ℝ,Plane) I ∞ C (Ioc (-R) 0 ×ˢ univ))
    (hloc : ∀ s : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), GaussAt e C p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ p ∈ Ioc (-r) 0 ×ˢ (univ : Set ℝ), GaussAt e C p := by
  apply PeriodicCollarProperty.exists_uniform_property_strip hT hR ?_ hloc
  intro t ht s
  apply gaussAt_periodic_iff e hper (p := (t,s)) ht.2
  have hn : Ioi (-R) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t,s+T) : Plane) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht.1,mem_univ _⟩
  have hstrip : Ioc (-R) 0 ×ˢ (univ : Set ℝ) ∈
      𝓝[Iic 0 ×ˢ univ] ((t,s+T) : Plane) := by
    apply Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hn))
    intro q hq
    exact ⟨⟨hq.2.1,hq.1.1⟩,mem_univ _⟩
  exact ((hc (t,s+T) ⟨ht,mem_univ _⟩).mono_of_mem_nhdsWithin hstrip).mdifferentiableWithinAt (by simp)

end SteklovLean.ConformalUniformGaussForm

/-- info: 'SteklovLean.ConformalUniformGaussForm.gaussAt_periodic_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalUniformGaussForm.gaussAt_periodic_iff

/-- info: 'SteklovLean.ConformalUniformGaussForm.exists_uniform_gauss_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalUniformGaussForm.exists_uniform_gauss_strip
