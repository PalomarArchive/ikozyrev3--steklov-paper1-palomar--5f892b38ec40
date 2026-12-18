module

public import SteklovLean.Palomar.Paper1.BridgeV2.ReadingDerivative
public import SteklovLean.Palomar.Paper1.BridgeV2.AmbientThickening
public import Mathlib.Geometry.Manifold.Immersion

/-! Actual boundary-compatible local normal forms derived from a C² ambient
reading. The reading is a constructed intermediate witness, not a new field
in Surface. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open AmbientThickening
variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n) (p : M)

theorem isImmersionAt_of_reading (f : Plane → (EuclideanSpace ℝ (Fin n))) (hf : ContDiff ℝ 2 f)
    (heq : (fun q ↦ f (extChartAt I p q)) =ᶠ[𝓝 p] S.position) :
    Manifold.IsImmersionAtOfComplement (EuclideanSpace ℝ (Fin (n-2))) I 𝓘(ℝ, (EuclideanSpace ℝ (Fin n))) 2 S.position p := by
  let d := chartAt (EuclideanHalfSpace 2) p
  let x : Plane := I (d p)
  have hinj : Function.Injective (fderiv ℝ f x) :=
    reading_fderiv_injective S p hf.contDiffAt heq
  obtain ⟨c, hxc, hc, hceq⟩ := exists_compatible_ambientChart f x hf hinj
  have hreadp : f x = S.position p := heq.self_of_nhds
  let V : Set (EuclideanHalfSpace 2) :=
    (fun a : EuclideanHalfSpace 2 ↦ (I a, (0 : Normal f x))) ⁻¹'
      (localThickening f x hf hinj).source
  have hV : IsOpen V := (localThickening f x hf hinj).open_source.preimage
    (I.continuous.prodMk continuous_const)
  obtain ⟨W, hWeq, hWopen, hpW⟩ := mem_nhds_iff.mp heq
  let U := (d.source ∩ d ⁻¹' V) ∩ W
  have hU : IsOpen U := (d.isOpen_inter_preimage hV).inter hWopen
  have hpU : p ∈ U :=
    ⟨⟨mem_chart_source _ _, center_mem_source f x hf hinj⟩, hpW⟩
  let D := d.restr U
  have hpD : p ∈ D.source := by
    rw [d.restr_source' U hU]
    exact ⟨mem_chart_source _ _, hpU⟩
  have hD : D ∈ IsManifold.maximalAtlas I 2 M :=
    restr_mem_maximalAtlas (contDiffGroupoid 2 I) (IsManifold.chart_mem_maximalAtlas p) hU
  apply (Manifold.IsImmersionAtOfComplement.congr_F (normalEquivFixed f x hinj)).mp
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt S.smooth.continuous.continuousAt
    (splitting f x hinj) D c hpD (hreadp ▸ hxc) hD hc
  intro y hy
  have hyrange : y ∈ range I := D.extend_target_subset_range hy
  have hinv : I (I.symm y) = y := I.right_inv hyrange
  have hsource := (D.extend I).map_target hy
  have hdsource : d.symm (I.symm y) ∈ d.source ∩ U := by
    rw [OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_coe_symm] at hsource
    change D.symm (I.symm y) ∈ D.source at hsource
    rw [d.restr_source' U hU] at hsource
    exact hsource
  have hdtarget : I.symm y ∈ d.target := by
    have hyt := hy
    rw [OpenPartialHomeomorph.extend_target] at hyt
    have ht := hyt.1
    change I.symm y ∈ (d.restr U).target at ht
    rw [d.restr_target U] at ht
    exact ht.1
  have hpV : I.symm y ∈ V := by
    have h := hdsource.2.1.2
    change d (d.symm (I.symm y)) ∈ V at h
    rw [d.right_inv hdtarget] at h
    exact h
  have hvalue : S.position (d.symm (I.symm y)) = f y := by
    have h := hWeq hdsource.2.2
    change f (I (d (d.symm (I.symm y)))) = S.position (d.symm (I.symm y)) at h
    rw [d.right_inv hdtarget, hinv] at h
    exact h.symm
  change c (S.position (d.symm (I.symm y))) = _
  rw [hvalue, hceq]
  change ambientChart f x hf hinj (f y) = splitting f x hinj (y, 0)
  apply ambientChart_normalForm f x hf hinj y
  change (I (I.symm y), (0 : Normal f x)) ∈ (localThickening f x hf hinj).source at hpV
  simpa only [hinv] using hpV

end Palomar.Paper1.BridgeV2
