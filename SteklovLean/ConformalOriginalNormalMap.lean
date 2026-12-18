module

public import SteklovLean.NormalFlowOldSide

@[expose] public section

/-! Return normal coordinates to the original manifold through its actual
inverse chart. Domain validity, smoothness and injectivity are explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalOriginalNormalMap
open ProductHalfPlaneC1Splice ConformalSourceMetricExtension ConformalExtendedMetricTensor
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)


def sourceMap (z : E) (φ : Plane → Plane) (p : Plane) : M :=
  (extChartAt I c).symm (reflectedPoint b z (φ p))

theorem sourceMap_coordinates (z : E) (φ : Plane → Plane) {p : Plane}
    (hp : reflectedPoint b z (φ p) ∈ (extChartAt I c).target) :
    extChartAt I c (sourceMap I b c z φ p) = reflectedPoint b z (φ p) :=
  (extChartAt I c).right_inv hp

theorem sourceMap_mem_source (z : E) (φ : Plane → Plane) {p : Plane}
    (hp : reflectedPoint b z (φ p) ∈ (extChartAt I c).target) :
    sourceMap I b c z φ p ∈ (chartAt H c).source := by
  simpa only [sourceMap, extChartAt_source] using (extChartAt I c).map_target hp

theorem reflectedPoint_injective (z : E) : Function.Injective (reflectedPoint b z) := by
  intro p q he
  have h0 := congrArg (fun y => b.repr y 0) he
  have h1 := congrArg (fun y => b.repr y 1) he
  simp [reflectedPoint] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

theorem sourceMap_injOn (z : E) (φ : Plane → Plane) {T : Set Plane}
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    (hφ : InjOn φ T) : InjOn (sourceMap I b c z φ) T := by
  intro p hp q hq he
  have hc := congrArg (extChartAt I c) he
  rw [sourceMap_coordinates I b c z φ (htarget hp),
    sourceMap_coordinates I b c z φ (htarget hq)] at hc
  exact hφ hp hq (reflectedPoint_injective b z hc)

theorem sourceMap_smooth (z : E) (φ : Plane → Plane) {T : Set Plane}
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    (hφ : ContDiffOn ℝ ∞ φ T) : ContMDiffOn 𝓘(ℝ, Plane) I ∞ (sourceMap I b c z φ) T := by
  have hr : ContDiffOn ℝ ∞ (fun p => reflectedPoint b z (φ p)) T :=
    (reflectedPoint_smooth b z).comp_contDiffOn hφ
  exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).comp hr.contMDiffOn htarget

/-- Exact reading of the ORIGINAL metric on the reflected chart vectors.
Identification with the manifold derivative is a separate chain-rule step. -/
theorem source_metric_reading (z : E) (φ : Plane → Plane) (p : Plane)
    (A B C : Plane → ℝ)
    (hA : A (φ p) = entry I b c z 0 0 (φ p))
    (hB : B (φ p) = -entry I b c z 0 1 (φ p))
    (hC : C (φ p) = entry I b c z 1 1 (φ p)) (v w : Plane) :
    chartMetric I c (sourceMap I b c z φ p)
      (reflectedVector b (fderiv ℝ φ p v)) (reflectedVector b (fderiv ℝ φ p w)) =
      tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) := by
  exact (ConformalExtendedNormalMetric.tensor_eq_source I b c z (φ p) A B C
    hA hB hC _ _).symm

end SteklovLean.ConformalOriginalNormalMap

/-- info: 'SteklovLean.ConformalOriginalNormalMap.sourceMap_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.sourceMap_coordinates

/-- info: 'SteklovLean.ConformalOriginalNormalMap.sourceMap_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.sourceMap_mem_source

/-- info: 'SteklovLean.ConformalOriginalNormalMap.reflectedPoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.reflectedPoint_injective

/-- info: 'SteklovLean.ConformalOriginalNormalMap.sourceMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.sourceMap_injOn

/-- info: 'SteklovLean.ConformalOriginalNormalMap.sourceMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.sourceMap_smooth

/-- info: 'SteklovLean.ConformalOriginalNormalMap.source_metric_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalMap.source_metric_reading
