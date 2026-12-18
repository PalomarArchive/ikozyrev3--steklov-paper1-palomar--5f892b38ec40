module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryMeasure
public import SteklovLean.Palomar.Paper1.Bridge.BoundaryModelMetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace Palomar.Paper1.BridgeV2
open SteklovLean
open Palomar.Paper1.Bridge (boundaryIdentity boundaryModel boundaryModel_eq identity_halfSpace_model transportMetric transportMetric_inner)
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)

def boundaryModelMetric {L : ℕ} (G : V2.Geometry (M := M) L) : ContMDiffRiemannianMetric boundaryModel ∞ Plane
    (fun q : M ↦ TangentSpace boundaryModel q) :=
  transportMetric boundaryModel_eq.symm (nativeMetric G.metric)

@[simp] theorem boundaryModelMetric_inner (q : M) (v w : Plane) :
    (boundaryModelMetric G).inner q v w = (nativeMetric G.metric).inner q v w :=
  transportMetric_inner _ _ _ _ _

include G in
theorem boundaryModel_compact : IsCompact (boundaryModel.boundary M) := by
  simpa only [boundaryModel_eq] using (boundary_compact G)

theorem mfderiv_model_congr {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K) (β : ℝ → M) (t : ℝ) :
    (show Plane from mfderiv 𝓘(ℝ, ℝ) J β t 1) =
      (show Plane from mfderiv 𝓘(ℝ, ℝ) K β t 1) := by
  subst K
  rfl

theorem metricAtOne_transportMetric {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (g : ContMDiffRiemannianMetric J ∞ Plane (fun q : M ↦ TangentSpace J q)) :
    ({ transportMetric h g with contMDiff := (transportMetric h g).contMDiff.of_le (by simp) } :
      ContMDiffRiemannianMetric K 1 Plane (fun q : M ↦ TangentSpace K q)) =
    transportMetric h ({ g with contMDiff := g.contMDiff.of_le (by simp) } :
      ContMDiffRiemannianMetric J 1 Plane (fun q : M ↦ TangentSpace J q)) := by
  subst K
  rfl

theorem measureOf_model_transport {J K : ModelWithCorners ℝ Plane (EuclideanHalfSpace 2)}
    [IsManifold J ∞ M] [IsManifold K ∞ M] (h : J = K)
    (hJ : J = I.transContinuousLinearEquiv boundaryIdentity)
    (g : ContMDiffRiemannianMetric J 1 Plane (fun q : M ↦ TangentSpace J q))
    (hb : IsCompact (J.boundary M)) :
    ConformalBoundaryMeasure.measureOf K boundaryIdentity (h.symm.trans hJ) (transportMetric h g)
      (by simpa only [← h] using hb) =
    ConformalBoundaryMeasure.measureOf J boundaryIdentity hJ g hb := by
  subst K
  rfl

def boundaryModelMetricOne {L : ℕ} (G : V2.Geometry (M := M) L) : ContMDiffRiemannianMetric boundaryModel 1 Plane
    (fun q : M ↦ TangentSpace boundaryModel q) :=
  { boundaryModelMetric G with contMDiff := (boundaryModelMetric G).contMDiff.of_le (by simp) }

theorem boundaryModelMetric_one :
    boundaryModelMetricOne G =
      transportMetric boundaryModel_eq.symm (nativeMetricOne G.metric) := by
  unfold boundaryModelMetricOne boundaryModelMetric
  rw [metricAtOne_transportMetric]
  rfl


theorem physicalMeasure_eq_model : physicalMeasure G =
    ConformalBoundaryMeasure.measureOf boundaryModel boundaryIdentity rfl
      (boundaryModelMetricOne G)
      (boundaryModel_compact G) := by
  rw [boundaryModelMetric_one]
  exact (measureOf_model_transport boundaryModel_eq.symm identity_halfSpace_model.symm
    (nativeMetricOne G.metric) (boundary_compact G)).symm

end Palomar.Paper1.BridgeV2
