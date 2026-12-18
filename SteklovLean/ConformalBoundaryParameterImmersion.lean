module

public import SteklovLean.ConformalSmoothCurveCollar
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Nondegenerate recovered parameters of actual boundary curves, with
positivity and smoothness of the reparameterized Fermi coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalBoundaryParameterImmersion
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

/-- The actual tangent of a boundary curve is the physical seam tangent scaled
by the derivative of its recovered angular parameter. -/
theorem mfderiv_curve_parameter (z : E) (c : M) (hz : z ∈ frontier (range I))
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {s : ℝ} (hs : (γ s).val ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    mfderiv 𝓘(ℝ,ℝ) I (fun t => (γ t).val) s 1 =
      deriv (fun t => parameter e z c (γ t).val) s •
        mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e z c) (parameter e z c (γ s).val) 1 := by
  let τ : ℝ → ℝ := fun t => parameter e z c (γ t).val
  have hcoord := ConformalSmoothCurveCollar.parameter_contMDiffAt e z c (γ s).val hs
  have hτ := hcoord.comp s (hγ s)
  change ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ τ s at hτ
  have he : physicalPoint e z c ∘ τ =ᶠ[𝓝 s] (fun t => (γ t).val) := by
    filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds hs)] with t ht
    exact (parameter_represents e z c (γ t).val hz ht (γ t).property).2.1
  have hp := smooth_physicalPoint e z c hz
    (parameter_represents e z c (γ s).val hz hs (γ s).property).1
  calc
    _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e z c ∘ τ) s 1 := by rw [he.mfderiv_eq]; rfl
    _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e z c) (τ s)
        (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) τ s 1) :=
      DFunLike.congr_fun (mfderiv_comp s (hp.mdifferentiableAt (by simp))
        (hτ.mdifferentiableAt (by simp))) 1
    _ = mfderiv 𝓘(ℝ,ℝ) I (physicalPoint e z c) (τ s) (deriv τ s • (1 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      simp only [smul_eq_mul,mul_one]
      rfl
    _ = _ := map_smul _ _ _

/-- Nonzero physical speed prevents degeneration of the actual angular
coordinate. No immersion of the boundary parameter is assumed. -/
theorem deriv_parameter_ne_zero (z : E) (c : M) (hz : z ∈ frontier (range I))
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {s : ℝ} (hs : (γ s).val ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hv : mfderiv 𝓘(ℝ,ℝ) I (fun t => (γ t).val) s 1 ≠ 0) :
    deriv (fun t => parameter e z c (γ t).val) s ≠ 0 := by
  intro he
  apply hv
  rw [mfderiv_curve_parameter e z c hz γ hγ hs,he,zero_smul]

/-- The coefficient produced by angular reparameterization of a stored actual
Fermi form is strictly positive wherever the physical curve has nonzero speed. -/
theorem reparameterized_coefficient_pos {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {t s : ℝ} (hs : (γ s).val ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hv : mfderiv 𝓘(ℝ,ℝ) I (fun u => (γ u).val) s 1 ≠ 0)
    (hq : (t,parameter e z c (γ s).val) ∈ Ioo (-Q.s) Q.s ×ˢ Ioo (-Q.s) Q.s) :
    0 < Q.a (t,parameter e z c (γ s).val) *
      (deriv (fun u => parameter e z c (γ u).val) s)^2 :=
  mul_pos (Q.positive_a _ hq)
    (sq_pos_of_ne_zero (deriv_parameter_ne_zero e z c Q.boundary γ hγ hs hv))

/-- The candidate angular coefficient is smooth on its genuine retained
coordinate domain, including its dependence on the derivative of the parameter. -/
theorem reparameterized_coefficient_contDiffAt {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {q : Plane} (hs : (γ q.2).val ∈ (chartAt (EuclideanHalfSpace 2) c).source)
    (hq : (q.1,parameter e z c (γ q.2).val) ∈ Ioo (-Q.s) Q.s ×ˢ Ioo (-Q.s) Q.s) :
    ContDiffAt ℝ ∞ (fun p : Plane => Q.a (p.1,parameter e z c (γ p.2).val) *
      (deriv (fun u => parameter e z c (γ u).val) p.2)^2) q := by
  have hc := ConformalSmoothCurveCollar.parameter_contMDiffAt e z c (γ q.2).val hs
  have hτ := (hc.comp q.2 (hγ q.2)).contDiffAt
  have hτ' := hτ.derivWithin (m := ∞) (by simp)
  have hK := contDiffAt_fst.prodMk (hτ.comp q contDiffAt_snd)
  have ha := (Q.smooth_a _ hq).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
  exact (ha.comp q hK).mul ((hτ'.comp q contDiffAt_snd).pow 2)

end SteklovLean.ConformalBoundaryParameterImmersion

/-- info: 'SteklovLean.ConformalBoundaryParameterImmersion.mfderiv_curve_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryParameterImmersion.mfderiv_curve_parameter

/-- info: 'SteklovLean.ConformalBoundaryParameterImmersion.deriv_parameter_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryParameterImmersion.deriv_parameter_ne_zero

/-- info: 'SteklovLean.ConformalBoundaryParameterImmersion.reparameterized_coefficient_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryParameterImmersion.reparameterized_coefficient_pos

/-- info: 'SteklovLean.ConformalBoundaryParameterImmersion.reparameterized_coefficient_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalBoundaryParameterImmersion.reparameterized_coefficient_contDiffAt
