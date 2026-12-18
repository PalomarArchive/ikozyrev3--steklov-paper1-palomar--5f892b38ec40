module

public import SteklovLean.ConformalReparameterizedGauss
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
namespace SteklovLean.ConformalCurveGaussForm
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

/-- Extract a real half-rectangle of exact coordinate equality from the actual
intrinsic germ, keeping both chart-source and retained-range conditions. -/
theorem exists_rectangle_data {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {s : ℝ} (hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s))
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)] patch e z c Q.F) :
    ∃ δ : ℝ, 0 < δ ∧
      MapsTo (fun q : Plane => (q.1,parameter e z c (γ q.2).val))
        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) (Ioc (-Q.s) 0 ×ˢ Ioo (-Q.s) Q.s) ∧
      EqOn (fun q => F (curveLift e γ q))
        (fun q : Plane => Q.F (q.1,parameter e z c (γ q.2).val))
        (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) ∧
      ∀ q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ),
        (γ q.2).val ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
  have hγc : Continuous γ :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hγ.continuous
  have hL : Continuous (curveLift e γ) :=
    (hγc.comp continuous_snd).prodMk
      ((continuous_fst.min continuous_const).subtype_mk _)
  have hLs : curveLift e γ (0,s) = (γ s,zeroTime) := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp [curveLift,zeroTime]
  have hn : {q : Plane | F (curveLift e γ q) = patch e z c Q.F (curveLift e γ q)} ∈
      𝓝 (0,s) := by
    have h := hL.continuousAt (x := ((0,s) : Plane))
    rw [ContinuousAt,hLs] at h
    exact h hg
  let V := γ ⁻¹' boundaryDomain e z c (Ioo (-Q.s) Q.s)
  have hV : IsOpen V := (isOpen_boundaryDomain e z c isOpen_Ioo).preimage hγc
  have hNV : Ioi (-Q.s) ×ˢ V ∈ 𝓝 ((0,s) : Plane) :=
    (isOpen_Ioi.prod hV).mem_nhds ⟨by change -Q.s < (0 : ℝ); linarith [Q.s_pos],hs⟩
  obtain ⟨δ,hδ,hδA⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hNV)
  have hmem {q : Plane} (hq : q ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) :
      q ∈ Metric.ball ((0,s) : Plane) δ := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,abs_lt,abs_lt]
    exact ⟨⟨hq.1.1,by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  refine ⟨δ,hδ,?_,?_,?_⟩
  · intro q hq
    have hh := hδA (hmem hq)
    exact ⟨⟨hh.2.1,hq.1.2⟩,hh.2.2.2⟩
  · intro q hq
    have hh := (hδA (hmem hq)).1
    change F (curveLift e γ q) = patch e z c Q.F (curveLift e γ q) at hh
    change F (curveLift e γ q) = Q.F (q.1,parameter e z c (γ q.2).val)
    rw [hh]
    change Q.F (min q.1 0,parameter e z c (γ q.2).val) = _
    rw [min_eq_left hq.1.2]
  · intro q hq
    exact (hδA (hmem hq)).2.2.1

/-- Actual Gauss metric on the SAME global normal map in smooth curve
coordinates, derived from its retained source germ rather than assumed. -/
theorem exists_gauss_rectangle {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun t => (γ t).val))
    {s : ℝ} (hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s))
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)] patch e z c Q.F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ), ∀ v w : Plane,
      inner ℝ
        (mfderivWithin 𝓘(ℝ,Plane) I (fun q => F (curveLift e γ q))
          (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) p v)
        (mfderivWithin 𝓘(ℝ,Plane) I (fun q => F (curveLift e γ q))
          (Ioc (-δ) 0 ×ˢ Ioo (s-δ) (s+δ)) p w) =
        v.1*w.1 + (Q.a (p.1,parameter e z c (γ p.2).val) *
          (deriv (fun t => parameter e z c (γ t).val) p.2)^2)*v.2*w.2 := by
  obtain ⟨δ,hδ,hm,he,hchart⟩ := exists_rectangle_data e Q γ hγ hs hg
  refine ⟨δ,hδ,?_⟩
  intro p hp v w
  have hc := parameter_contMDiffAt e z c (γ p.2).val (hchart p hp)
  have hτ := (hc.comp p.2 (hγ p.2)).contDiffAt
  exact ConformalReparameterizedGauss.gauss_of_eqOn e Q he hm hp
    (hτ.differentiableAt (by simp)) v w

end SteklovLean.ConformalCurveGaussForm

/-- info: 'SteklovLean.ConformalCurveGaussForm.exists_rectangle_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCurveGaussForm.exists_rectangle_data

/-- info: 'SteklovLean.ConformalCurveGaussForm.exists_gauss_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCurveGaussForm.exists_gauss_rectangle
