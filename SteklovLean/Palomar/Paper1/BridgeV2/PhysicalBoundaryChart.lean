module
public import SteklovLean.Palomar.Paper1.BridgeV2.CanonicalBoundaryCharts
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Metric Filter
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean FullChartBoundaryParameter FullChartBoundaryTransition FullChartAffineWeakJet
open Palomar.Paper1.Bridge (boundaryModel boundaryIdentity boundaryModel_eq identity_halfSpace_model)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  [Nonempty (Boundary (M := M))]
  (z : Plane) (c : M) (hz : z ∈ frontier (range boundaryModel))

def physicalBoundaryChart : OpenPartialHomeomorph ℝ (Boundary (M := M)) := by
  classical
  let inv (t : ℝ) : Boundary (M := M) := if ht : t ∈ parameterDomain boundaryIdentity z c then
    ⟨physicalPoint boundaryIdentity z c t,by
      change I.IsBoundaryPoint _
      simpa only [boundaryModel_eq] using physicalPoint_isBoundaryPoint boundaryIdentity z c hz ht⟩
    else Classical.choice (inferInstance : Nonempty (Boundary (M := M)))
  have hi {t : ℝ} (ht : t ∈ parameterDomain boundaryIdentity z c) :
      (inv t : M) = physicalPoint boundaryIdentity z c t := by simp only [inv,dite_eq_left ht]
  refine {
    toFun := inv
    invFun := fun q ↦ boundaryCoordinate boundaryIdentity z c (q : M)
    source := parameterDomain boundaryIdentity z c
    target := Subtype.val ⁻¹' (chartAt (EuclideanHalfSpace 2) c).source
    map_source' := ?_
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := isOpen_parameterDomain boundaryIdentity z c hz
    open_target := (chartAt (EuclideanHalfSpace 2) c).open_source.preimage continuous_subtype_val
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_}
  · intro t ht
    change (inv t : M) ∈ (chartAt (EuclideanHalfSpace 2) c).source
    rw [hi ht]
    exact physicalPoint_mem_source boundaryIdentity z c ht
  · intro q hq
    exact boundaryCoordinate_mem_domain boundaryIdentity z c hz hq
      (by
        have h : I.IsBoundaryPoint (q : M) := q.property
        simpa only [boundaryModel_eq] using h)
  · intro t ht
    rw [hi ht]
    exact boundaryCoordinate_physicalPoint boundaryIdentity z c ht
  · intro q hq
    apply Subtype.ext
    rw [hi (boundaryCoordinate_mem_domain boundaryIdentity z c hz hq
      (by
        have h : I.IsBoundaryPoint (q : M) := q.property
        simpa only [boundaryModel_eq] using h))]
    exact physicalPoint_boundaryCoordinate boundaryIdentity z c hz hq
      (by
        have h : I.IsBoundaryPoint (q : M) := q.property
        simpa only [boundaryModel_eq] using h)
  · apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply ContinuousOn.congr (f := physicalPoint boundaryIdentity z c)
    · intro t ht
      exact (contMDiffAt_physicalPoint_smooth boundaryIdentity z c hz ht).continuousAt.continuousWithinAt
    · intro t ht
      exact hi ht
  · have hc : ContinuousOn (extChartAt boundaryModel c)
        (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using continuousOn_extChartAt c
    have hf : ContinuousOn (boundaryCoordinate boundaryIdentity z c)
        (chartAt (EuclideanHalfSpace 2) c).source :=
      (((continuous_apply (1 : Fin 2)).comp_continuousOn
        ((coordinateFrame boundaryIdentity).continuous.comp_continuousOn hc)).sub continuousOn_const)
    exact hf.comp continuous_subtype_val.continuousOn (fun _ hq ↦ hq)
theorem physicalBoundaryChart_source : (physicalBoundaryChart z c hz).source =
    parameterDomain boundaryIdentity z c := rfl

theorem physicalBoundaryChart_coe {t : ℝ}
    (ht : t ∈ parameterDomain boundaryIdentity z c) :
    (physicalBoundaryChart z c hz t : M) = physicalPoint boundaryIdentity z c t := by
  classical
  change (↑(if h : t ∈ parameterDomain boundaryIdentity z c then
    (⟨physicalPoint boundaryIdentity z c t,_⟩ : Boundary (M := M)) else
      Classical.choice (inferInstance : Nonempty (Boundary (M := M)))) : M) = _
  simp only [dite_eq_left ht]

theorem physicalBoundaryChart_regularCurve : V2.RegularCurve (physicalBoundaryChart z c hz) := by
  have he {t : ℝ} (ht : t ∈ (physicalBoundaryChart z c hz).source) :
      (fun s ↦ (physicalBoundaryChart z c hz s : M)) =ᶠ[𝓝 t]
        physicalPoint boundaryIdentity z c := by
    filter_upwards [(physicalBoundaryChart z c hz).open_source.mem_nhds ht] with s hs
    exact physicalBoundaryChart_coe z c hz hs
  constructor
  · intro t ht
    have hp := contMDiffAt_physicalPoint_smooth boundaryIdentity z c hz ht
    have hp' : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ (physicalPoint boundaryIdentity z c) t := by
      simpa only [boundaryModel_eq] using hp
    exact ((he ht).contMDiffAt_iff.mpr hp').contMDiffWithinAt
  · intro t ht
    unfold V2.velocity
    rw [(he ht).mfderiv_eq]
    have hd := FullChartBoundaryLength.mfderiv_physicalPoint_one boundaryIdentity z c hz ht
    have hn := ImmersionChartConormal.axis_ne_zero (I := boundaryModel)
      (halfSpaceBasis boundaryIdentity) c (physicalPoint boundaryIdentity z c t)
      (physicalPoint_mem_source boundaryIdentity z c ht) (1 : Fin 2)
    have hne : mfderiv 𝓘(ℝ,ℝ) I (physicalPoint boundaryIdentity z c) t 1 ≠ 0 := by
      have hn₀ := hd.trans_ne hn
      change @Ne Plane _ 0 at hn₀ ⊢
      rw [identity_halfSpace_model] at hn₀
      exact hn₀
    intro hzero
    apply hne
    exact (tangentSpaceCast I _ _).injective (hzero.trans (map_zero _).symm)
end Palomar.Paper1.BridgeV2
