module

public import SteklovLean.ConformalOriginalNormalMap

@[expose] public section

/-! The genuine one-sided manifold derivative of the original normal map,
identified with the reflected coordinate derivative in the source frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalOriginalNormalDerivative
open ProductHalfPlaneC1Splice ConformalSourceMetricExtension ConformalExtendedMetricTensor
open ConformalOriginalNormalMap
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
  (b : Basis (Fin 2) ℝ E) (c : M)



def sourceDerivative (z : E) (φ : Plane → Plane) (p : Plane) :
    Plane →L[ℝ] TangentSpace I (sourceMap I b c z φ p) :=
  ((chartFrame I c (sourceMap I b c z φ p) : E →L[ℝ] TangentSpace I
    (sourceMap I b c z φ p)).comp (reflectedLinear b)).comp (fderiv ℝ φ p)

theorem sourceMap_hasMFDerivWithinAt (z : E) (φ : Plane → Plane) {T : Set Plane}
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    {p : Plane} (hp : p ∈ T) (hφ : DifferentiableAt ℝ φ p) :
    HasMFDerivWithinAt 𝓘(ℝ, Plane) I (sourceMap I b c z φ) T p
      (sourceDerivative I b c z φ p) := by
  have hq := sourceMap_mem_source I b c z φ (htarget hp)
  have hframe : (chartFrame I c (sourceMap I b c z φ p) : E →L[ℝ]
      TangentSpace I (sourceMap I b c z φ p)) =
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I c).symm (range I)
        (reflectedPoint b z (φ p)) := by
    rw [chartFrame_eq_symmL I hq, TangentBundle.symmL_trivializationAt hq,
      sourceMap_coordinates I b c z φ (htarget hp)]
  have hinv := (mdifferentiableWithinAt_extChartAt_symm
    (I := I) (x := c) (htarget hp)).hasMFDerivWithinAt
  rw [← hframe] at hinv
  have hcoord := ((reflectedPoint_hasFDerivAt b z (φ p)).comp p hφ.hasFDerivAt).hasFDerivWithinAt (s := T)
  have hmaps : MapsTo (reflectedPoint b z ∘ φ) T (range I) :=
    fun q hq => extChartAt_target_subset_range c (htarget hq)
  have hcomp := HasMFDerivWithinAt.comp (u := range I)
    (f := reflectedPoint b z ∘ φ) (g := (extChartAt I c).symm) p
    hinv hcoord.hasMFDerivWithinAt hmaps
  exact hcomp

theorem sourceMap_mfderivWithin (z : E) (φ : Plane → Plane) {T : Set Plane}
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    {p : Plane} (hp : p ∈ T) (hφ : DifferentiableAt ℝ φ p)
    (hunique : UniqueMDiffWithinAt 𝓘(ℝ, Plane) T p) :
    mfderivWithin 𝓘(ℝ, Plane) I (sourceMap I b c z φ) T p =
      sourceDerivative I b c z φ p :=
  (sourceMap_hasMFDerivWithinAt I b c z φ htarget hp hφ).mfderivWithin hunique

/-- The actual manifold derivative pulls the original metric back to the
continued coefficient tensor; valid also at boundary points with unique
one-sided differential. -/
theorem source_metric_pullback (z : E) (φ : Plane → Plane) {T : Set Plane}
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) T (extChartAt I c).target)
    {p : Plane} (hp : p ∈ T) (hφ : DifferentiableAt ℝ φ p)
    (hunique : UniqueMDiffWithinAt 𝓘(ℝ, Plane) T p)
    (A B C : Plane → ℝ)
    (hA : A (φ p) = entry I b c z 0 0 (φ p))
    (hB : B (φ p) = -entry I b c z 0 1 (φ p))
    (hC : C (φ p) = entry I b c z 1 1 (φ p)) (v w : Plane) :
    inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I (sourceMap I b c z φ) T p v)
      (mfderivWithin 𝓘(ℝ, Plane) I (sourceMap I b c z φ) T p w) =
      tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) := by
  rw [sourceMap_mfderivWithin I b c z φ htarget hp hφ hunique]
  change inner ℝ (chartFrameFib I c (sourceMap I b c z φ p)
    (reflectedLinear b (fderiv ℝ φ p v)))
    (chartFrameFib I c (sourceMap I b c z φ p) (reflectedLinear b (fderiv ℝ φ p w))) = _
  rw [reflectedLinear_apply, reflectedLinear_apply]
  exact source_metric_reading I b c z φ p A B C hA hB hC v w

/-- The old half-rectangle has a unique differential even on its seam. -/
theorem uniqueMDiffWithinAt_old_rectangle (r : ℝ) {p : Plane}
    (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r) :
    UniqueMDiffWithinAt 𝓘(ℝ, Plane) (Ioc (-r) 0 ×ˢ Ioo (-r) r) p :=
  (((uniqueDiffOn_Ioc (-r) 0).prod (uniqueDiffOn_Ioo (-r) r)) p hp).uniqueMDiffWithinAt

/-- Exact original-metric pullback on the one-sided normal rectangle. -/
theorem source_metric_pullback_old_rectangle (z : E) (φ : Plane → Plane) (r : ℝ)
    (htarget : MapsTo (fun p => reflectedPoint b z (φ p)) (Ioc (-r) 0 ×ˢ Ioo (-r) r) (extChartAt I c).target)
    {p : Plane} (hp : p ∈ Ioc (-r) 0 ×ˢ Ioo (-r) r) (hφ : DifferentiableAt ℝ φ p)
    (A B C : Plane → ℝ)
    (hA : A (φ p) = entry I b c z 0 0 (φ p))
    (hB : B (φ p) = -entry I b c z 0 1 (φ p))
    (hC : C (φ p) = entry I b c z 1 1 (φ p)) (v w : Plane) :
    inner ℝ (mfderivWithin 𝓘(ℝ, Plane) I (sourceMap I b c z φ) (Ioc (-r) 0 ×ˢ Ioo (-r) r) p v)
      (mfderivWithin 𝓘(ℝ, Plane) I (sourceMap I b c z φ) (Ioc (-r) 0 ×ˢ Ioo (-r) r) p w) =
      tensor A B C (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) := by
  exact source_metric_pullback I b c z φ htarget hp hφ
    (uniqueMDiffWithinAt_old_rectangle r hp) A B C hA hB hC v w

end SteklovLean.ConformalOriginalNormalDerivative

/-- info: 'SteklovLean.ConformalOriginalNormalDerivative.sourceMap_hasMFDerivWithinAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalDerivative.sourceMap_hasMFDerivWithinAt

/-- info: 'SteklovLean.ConformalOriginalNormalDerivative.sourceMap_mfderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalDerivative.sourceMap_mfderivWithin

/-- info: 'SteklovLean.ConformalOriginalNormalDerivative.source_metric_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalDerivative.source_metric_pullback

/-- info: 'SteklovLean.ConformalOriginalNormalDerivative.uniqueMDiffWithinAt_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalDerivative.uniqueMDiffWithinAt_old_rectangle

/-- info: 'SteklovLean.ConformalOriginalNormalDerivative.source_metric_pullback_old_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalOriginalNormalDerivative.source_metric_pullback_old_rectangle
