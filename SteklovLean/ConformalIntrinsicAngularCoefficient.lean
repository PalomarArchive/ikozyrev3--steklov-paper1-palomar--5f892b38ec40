module

public import SteklovLean.ConformalCurveGaussForm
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
namespace SteklovLean.ConformalIntrinsicAngularCoefficient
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

/-- All old half-rectangles give the same derivative as the whole old half-plane
at their own points. No differentiability hypothesis is needed for locality. -/
theorem mfderivWithin_rectangle_eq (C : Plane → M) {r l u : ℝ} {p : Plane}
    (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo l u) :
    mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p =
      mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p := by
  apply mfderivWithin_congr_set
  filter_upwards [(isOpen_Ioi.prod isOpen_Ioo).mem_nhds
    (show p ∈ Ioi (-r) ×ˢ Ioo l u from ⟨hp.1.1,hp.2⟩)] with q hq
  apply propext
  exact ⟨fun h => ⟨h.1.2,mem_univ _⟩,fun h => ⟨⟨hq.1,h.1⟩,hq.2⟩⟩

/-- A chart-independent scalar: squared length of the original map's angular
velocity, computed within the whole original half-plane. -/
def coefficient (C : Plane → M) (p : Plane) : ℝ :=
  inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p (0,1))
    (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p (0,1))

/-- A local actual Gauss formula identifies the ONE intrinsic scalar exactly. -/
theorem coefficient_eq {C : Plane → M} {a : Plane → ℝ} {r l u : ℝ} {p : Plane}
    (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo l u)
    (hg : ∀ v w : Plane,
      inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-r) 0 ×ˢ Ioo l u) p w) =
        v.1*w.1 + a p*v.2*w.2) : coefficient e C p = a p := by
  have h := hg (0,1) (0,1)
  rw [mfderivWithin_rectangle_eq e C hp] at h
  simpa only [coefficient,zero_mul,one_mul,mul_one,zero_add] using h

/-- A single intrinsic scalar has smooth positive local readings and the exact
original metric at the seam, derived from the retained actual source germ. -/
theorem exists_positive_smooth_reading {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    (hv : ∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) I (fun s => (γ s).val) t 1 ≠ 0)
    {s : ℝ} (hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s))
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)] patch e z c Q.F) :
    let C : Plane → M := fun q => F (curveLift e γ q)
    ∃ δ : ℝ, 0 < δ ∧
      EqOn (coefficient e C) (fun q : Plane => Q.a (q.1,parameter e z c (γ q.2).val) *
        (deriv (fun t => parameter e z c (γ t).val) q.2)^2)
        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∧
      ContDiffOn ℝ ∞ (coefficient e C) (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∧
      (∀ p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), 0 < coefficient e C p) ∧
      ∀ p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), ∀ v w : Plane,
        inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p v)
          (mfderivWithin 𝓘(ℝ,Plane) I C (Iic 0 ×ˢ univ) p w) =
          v.1*w.1 + coefficient e C p*v.2*w.2 := by
  dsimp only
  let C : Plane → M := fun q => F (curveLift e γ q)
  let a : Plane → ℝ := fun q => Q.a (q.1,parameter e z c (γ q.2).val) *
    (deriv (fun t => parameter e z c (γ t).val) q.2)^2
  obtain ⟨δ,hδ,hm,he,hchart⟩ := ConformalCurveGaussForm.exists_rectangle_data e Q γ hγ hs hg
  have hgauss (p : Plane) (hp : p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) (v w : Plane) :
      inner ℝ (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I C (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) p w) =
        v.1*w.1 + a p*v.2*w.2 := by
    have hc := parameter_contMDiffAt e z c (γ p.2).val (hchart p hp)
    have hτ := (hc.comp p.2 (hγ p.2)).contDiffAt
    exact ConformalReparameterizedGauss.gauss_of_eqOn e Q he hm hp
      (hτ.differentiableAt (by simp)) v w
  have ha : EqOn (coefficient e C) a (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) :=
    fun p hp => coefficient_eq e hp (hgauss p hp)
  have hfull (p : Plane) (hp : p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) :
      (p.1,parameter e z c (γ p.2).val) ∈ Ioo (-Q.s) Q.s ×ˢ Ioo (-Q.s) Q.s := by
    have h := hm hp
    exact ⟨⟨h.1.1,lt_of_le_of_lt h.1.2 Q.s_pos⟩,h.2⟩
  refine ⟨δ,hδ,ha,?_,?_,?_⟩
  · have hsm : ContDiffOn ℝ ∞ a (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) := by
      intro p hp
      exact (ConformalBoundaryParameterImmersion.reparameterized_coefficient_contDiffAt
        e Q γ hγ (hchart p hp) (hfull p hp)).contDiffWithinAt
    exact hsm.congr (fun p hp => ha hp)
  · intro p hp
    change 0 < coefficient e C p
    rw [ha hp]
    exact ConformalBoundaryParameterImmersion.reparameterized_coefficient_pos
      e Q γ hγ (hchart p hp) (hv p.2) (hfull p hp)
  · intro p hp v w
    have h := hgauss p hp v w
    rw [mfderivWithin_rectangle_eq e C hp,← ha hp] at h
    exact h

end SteklovLean.ConformalIntrinsicAngularCoefficient

/-- info: 'SteklovLean.ConformalIntrinsicAngularCoefficient.mfderivWithin_rectangle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicAngularCoefficient.mfderivWithin_rectangle_eq

/-- info: 'SteklovLean.ConformalIntrinsicAngularCoefficient.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicAngularCoefficient.coefficient_eq

/-- info: 'SteklovLean.ConformalIntrinsicAngularCoefficient.exists_positive_smooth_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalIntrinsicAngularCoefficient.exists_positive_smooth_reading
