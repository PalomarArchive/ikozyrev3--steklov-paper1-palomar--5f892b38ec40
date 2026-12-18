module

public import SteklovLean.ConformalBoundaryParameterImmersion
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Exact original Gauss form under angular reparameterization, including
the boundary seam via unique within-domain derivatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalReparameterizedGauss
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

/-- Exact differential of the angular change; the normal variable is unchanged. -/
theorem angularMap_mfderivWithin {τ : ℝ → ℝ} {r l u : ℝ} {p : Plane}
    (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo l u) (hτ : DifferentiableAt ℝ τ p.2) (v : Plane) :
    mfderivWithin 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) (fun q : Plane => (q.1,τ q.2))
      (Ioc (-r) 0 ×ˢ Ioo l u) p v = (v.1,deriv τ p.2 * v.2) := by
  have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hτ.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  dsimp only [Function.comp_def] at hD
  have huq : UniqueMDiffWithinAt 𝓘(ℝ,Plane) (Ioc (-r) 0 ×ˢ Ioo l u) p :=
    (((uniqueDiffOn_Ioc (-r) 0).prod (uniqueDiffOn_Ioo l u)) p hp).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_mfderiv huq hD.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv,hD.fderiv]
  rfl

/-- Actual original metric of the stored Fermi map composed with an angular
change. This is a within-domain statement, including normal time zero. -/
theorem gauss_comp {z : E} {c : M} (Q : Data e z c) {τ : ℝ → ℝ} {r l u : ℝ}
    (hm : MapsTo (fun q : Plane => (q.1,τ q.2)) (Ioc (-r) 0 ×ˢ Ioo l u)
      (Ioc (-Q.s) 0 ×ˢ Ioo (-Q.s) Q.s))
    {p : Plane} (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo l u) (hτ : DifferentiableAt ℝ τ p.2)
    (v w : Plane) :
    inner ℝ
      (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => Q.F (q.1,τ q.2))
        (Ioc (-r) 0 ×ˢ Ioo l u) p v)
      (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => Q.F (q.1,τ q.2))
        (Ioc (-r) 0 ×ˢ Ioo l u) p w) =
      v.1*w.1 + (Q.a (p.1,τ p.2) * (deriv τ p.2)^2)*v.2*w.2 := by
  let K : Plane → Plane := fun q => (q.1,τ q.2)
  have hD := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hτ.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  dsimp only [Function.comp_def] at hD
  have huq : UniqueMDiffWithinAt 𝓘(ℝ,Plane) (Ioc (-r) 0 ×ˢ Ioo l u) p :=
    (((uniqueDiffOn_Ioc (-r) 0).prod (uniqueDiffOn_Ioo l u)) p hp).uniqueMDiffWithinAt
  have hd := mfderivWithin_comp p ((Q.smooth_F _ (hm hp)).mdifferentiableWithinAt (by simp))
    hD.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt hm huq
  have hv := angularMap_mfderivWithin hp hτ v
  have hw := angularMap_mfderivWithin hp hτ w
  dsimp only [Function.comp_def] at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply,hv,hw]
  calc
    _ = v.1*w.1 + Q.a (p.1,τ p.2) * (deriv τ p.2*v.2) * (deriv τ p.2*w.2) :=
      Q.gauss (p.1,τ p.2) (hm hp) (v.1,deriv τ p.2*v.2) (w.1,deriv τ p.2*w.2)
    _ = _ := by ring

/-- Exact equality on the actual parameter domain transfers the same original
Gauss form to the global normal map's coordinate expression. -/
theorem gauss_of_eqOn {z : E} {c : M} (Q : Data e z c) {τ : ℝ → ℝ} {r l u : ℝ}
    {C : Plane → M}
    (he : EqOn C (fun q : Plane => Q.F (q.1,τ q.2)) (Ioc (-r) 0 ×ˢ Ioo l u))
    (hm : MapsTo (fun q : Plane => (q.1,τ q.2)) (Ioc (-r) 0 ×ˢ Ioo l u)
      (Ioc (-Q.s) 0 ×ˢ Ioo (-Q.s) Q.s))
    {p : Plane} (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo l u) (hτ : DifferentiableAt ℝ τ p.2)
    (v w : Plane) :
    inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p v)
      (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p w) =
      v.1*w.1 + (Q.a (p.1,τ p.2) * (deriv τ p.2)^2)*v.2*w.2 := by
  have hd : mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p =
      mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => Q.F (q.1,τ q.2))
        (Ioc (-r) 0 ×ˢ Ioo l u) p :=
    mfderivWithin_congr_of_mem (fun q hq => he hq) hp
  have hi := congrArg (fun y : M => fun v w : E =>
    @inner ℝ (TangentSpace I y) inferInstance v w) (he hp)
  rw [hd]
  exact (congrFun (congrFun hi
    (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => Q.F (q.1,τ q.2))
      (Ioc (-r) 0 ×ˢ Ioo l u) p v))
    (mfderivWithin 𝓘(ℝ,Plane) I (fun q : Plane => Q.F (q.1,τ q.2))
      (Ioc (-r) 0 ×ˢ Ioo l u) p w)).trans (gauss_comp e Q hm hp hτ v w)

end SteklovLean.ConformalReparameterizedGauss

/-- info: 'SteklovLean.ConformalReparameterizedGauss.angularMap_mfderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReparameterizedGauss.angularMap_mfderivWithin

/-- info: 'SteklovLean.ConformalReparameterizedGauss.gauss_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReparameterizedGauss.gauss_comp

/-- info: 'SteklovLean.ConformalReparameterizedGauss.gauss_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalReparameterizedGauss.gauss_of_eqOn
