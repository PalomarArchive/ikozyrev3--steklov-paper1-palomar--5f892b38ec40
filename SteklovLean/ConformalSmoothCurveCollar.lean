module

public import SteklovLean.ConformalNormalMapGerms

@[expose] public section

/-! Smooth old-side pullback of the global normal map along actual smooth
boundary curves, using retained source Fermi patches and their proved germs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module Filter Metric
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSmoothCurveCollar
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

/-- The recovered boundary coordinate is smooth in the original manifold chart. -/
theorem parameter_contMDiffAt (z : E) (c p : M)
    (hp : p ∈ (chartAt (EuclideanHalfSpace 2) c).source) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (parameter e z c) p := by
  have ha : ContDiff ℝ ∞ (ConformalReflectedLinearInverse.inversePoint b z) :=
    (ConformalReflectedLinearInverse.inverseLinear b).contDiff.comp
      (contDiff_id.sub contDiff_const)
  exact ha.snd.contMDiff.contMDiffAt.comp p (contMDiffAt_extChartAt' hp)

/-- Clipping the time only defines the map off the old half-plane; smoothness
below is asserted within that half-plane, where the time is unchanged. -/
def curveLift (γ : ℝ → ∂M) (q : Plane) : ∂M × OldTime :=
  (γ q.2,⟨min q.1 0,by change min q.1 (0 : ℝ) ≤ 0; exact min_le_right _ _⟩)

/-- A genuine smooth boundary curve and a proved local patch germ give smoothness
of the SAME global map on a relative neighborhood of the old-side seam. -/
theorem exists_smooth_neighborhood {z : E} {c : M} (Q : Data e z c)
    (γ : ℝ → ∂M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ (fun s => (γ s).val))
    {s : ℝ} (hs : γ s ∈ boundaryDomain e z c (Ioo (-Q.s) Q.s))
    {F : ∂M × OldTime → M}
    (hg : F =ᶠ[𝓝 (γ s,zeroTime)] patch e z c Q.F) :
    ∃ U : Set Plane, IsOpen U ∧ (0,s) ∈ U ∧
      ContMDiffOn 𝓘(ℝ,Plane) I ∞ (fun q => F (curveLift e γ q))
        (U ∩ (Iic 0 ×ˢ univ)) := by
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
  let A := {q : Plane | F (curveLift e γ q) = patch e z c Q.F (curveLift e γ q)}
  let U := interior A ∩ (Ioi (-Q.s) ×ˢ V)
  have hU : IsOpen U := isOpen_interior.inter (isOpen_Ioi.prod hV)
  refine ⟨U,hU,⟨mem_interior_iff_mem_nhds.mpr hn,⟨by change -Q.s < (0 : ℝ); linarith [Q.s_pos],hs⟩⟩,?_⟩
  let K : Plane → Plane := fun q => (q.1,parameter e z c (γ q.2).val)
  have hK : ContMDiffOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ K (U ∩ (Iic 0 ×ˢ univ)) := by
    intro q hq
    have hp := parameter_contMDiffAt e z c (γ q.2).val hq.1.2.2.1
    exact (contDiff_fst.contMDiff.contMDiffAt.prodMk_space
      ((hp.comp q.2 (hγ q.2)).comp q contDiff_snd.contMDiff.contMDiffAt)).contMDiffWithinAt
  have hm : MapsTo K (U ∩ (Iic 0 ×ˢ univ)) (Ioc (-Q.s) 0 ×ˢ Ioo (-Q.s) Q.s) := by
    intro q hq
    exact ⟨⟨hq.1.2.1,hq.2.1⟩,hq.1.2.2.2⟩
  apply (Q.smooth_F.comp hK hm).congr
  intro q hq
  have he := interior_subset hq.1.1
  change F (curveLift e γ q) = Q.F (K q)
  change F (curveLift e γ q) = patch e z c Q.F (curveLift e γ q) at he
  rw [he]
  change Q.F (min q.1 0,parameter e z c (γ q.2).val) = Q.F (q.1,parameter e z c (γ q.2).val)
  rw [min_eq_left hq.2.1]

end SteklovLean.ConformalSmoothCurveCollar

/-- info: 'SteklovLean.ConformalSmoothCurveCollar.parameter_contMDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothCurveCollar.parameter_contMDiffAt

/-- info: 'SteklovLean.ConformalSmoothCurveCollar.exists_smooth_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothCurveCollar.exists_smooth_neighborhood
