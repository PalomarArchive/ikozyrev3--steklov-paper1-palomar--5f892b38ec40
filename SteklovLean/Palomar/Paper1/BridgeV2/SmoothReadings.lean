module

public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryExtension
public import SteklovLean.Palomar.Paper1.BridgeV2.LocalizeReading
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

/-! B1: globally C² ambient readings agreeing near each original source point.
This compatibility module temporarily uses the legacy module convention of
FixedBoundaryScalarExtension; no existing library source is changed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace Palomar.Paper1.BridgeV2
open Palomar.Paper1.Bridge (identity_halfSpace_model)
variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} {G : V2.Geometry (M := M) L} (S : V2.Exterior G n)

def HasSmoothReading (p : M) : Prop :=
  ∃ f : Plane → (EuclideanSpace ℝ (Fin n)), ContDiff ℝ 2 f ∧
    (fun q ↦ f (extChartAt I p q)) =ᶠ[𝓝 p] S.position

theorem hasSmoothReading_of_interior (p : M) (hp : p ∉ I.boundary M) :
    HasSmoothReading S p := by
  have hi : I.IsInteriorPoint p := (I.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hp
  have htarget : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hi)
  have hinv : ContMDiffAt 𝓘(ℝ, Plane) I 2 (extChartAt I p).symm (extChartAt I p p) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt htarget).of_le
      (by norm_num)
  have hraw : ContDiffAt ℝ 2 (S.position ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    contMDiffAt_iff_contDiffAt.mp
      ((S.smooth.of_le (by norm_num)).contMDiffAt.comp _ hinv)
  obtain ⟨f, hf, heq⟩ := exists_global_reading_of_contDiffAt hraw
  refine ⟨f, hf, ?_⟩
  have hc := continuousAt_extChartAt (I := I) p
  filter_upwards [heq.comp_tendsto hc, (isOpen_extChartAt_source (I := I) p).mem_nhds
    (mem_extChartAt_source p)] with q hq hqsource
  simpa only [Function.comp_apply, (extChartAt I p).left_inv hqsource] using hq

theorem hasSmoothReading_of_boundary (p : M) (hp : p ∈ I.boundary M) :
    HasSmoothReading S p := by
  let e := ContinuousLinearEquiv.refl ℝ Plane
  let L := SteklovLean.HalfSpaceBoundaryPrimitive.fromPair e
  let x := extChartAt I p p
  obtain ⟨r, hr, htarget, A, hA, heq⟩ := exists_position_boundary_extension S p hp
  have hAc : ContDiffAt ℝ 2 A (L.symm x) :=
    hA.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hraw : ContDiffAt ℝ 2 (A ∘ L.symm) x :=
    hAc.comp x L.symm.contDiff.contDiffAt
  obtain ⟨f, hf, hfg⟩ := exists_global_reading_of_contDiffAt hraw
  refine ⟨f, hf, ?_⟩
  have hc := continuousAt_extChartAt (I := I) p
  have hpair := L.symm.continuousAt.comp hc
  have hball : ∀ᶠ q in 𝓝 p, L.symm (extChartAt I p q) ∈ Metric.ball (L.symm x) r :=
    hpair.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hm : L ⁻¹' range I = SteklovLean.PlanarFluxOneSided.positive := by
    simpa only [e, identity_halfSpace_model] using
      SteklovLean.HalfSpaceBoundaryPrimitive.preimage_range e
  filter_upwards [hfg.comp_tendsto hc, hball,
    (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)] with q hq hqb hqs
  have hpositive : L.symm (extChartAt I p q) ∈ SteklovLean.PlanarFluxOneSided.positive := by
    rw [← hm]
    simp only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨chartAt (EuclideanHalfSpace 2) p q, rfl⟩
  have hread := heq ⟨hpositive, hqb⟩
  change A (L.symm (extChartAt I p q)) =
    S.position ((extChartAt I p).symm (L (L.symm (extChartAt I p q)))) at hread
  rw [ContinuousLinearEquiv.apply_symm_apply, (extChartAt I p).left_inv hqs] at hread
  exact hq.trans hread

theorem hasSmoothReading (p : M) : HasSmoothReading S p := by
  by_cases hp : p ∈ I.boundary M
  · exact hasSmoothReading_of_boundary S p hp
  · exact hasSmoothReading_of_interior S p hp

end Palomar.Paper1.BridgeV2
