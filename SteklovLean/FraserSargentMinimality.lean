module

public import SteklovLean.FraserSargentSecondFundamentalForm
public import SteklovLean.ConformalTwoDimensionalTrace

@[expose] public section

/-! # Minimality for the actual Fraser–Sargent immersion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
namespace SteklovLean.FraserSargentMinimality
open FraserSargentHalfCylinderCharts FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentLocalThickening
open HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionMinimalCoordinates HigherCodimensionMinimalCoordinateTrace

/-- The canonical mean curvature vanishes for the induced metric, including
at boundary points of the complete half-cylinder. -/
theorem pointwiseMeanCurvature_eq_zero (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (hE : Module.finrank ℝ Model2 = 2) (p : HalfCylinder T) :
    pointwiseMeanCurvature (exteriorC2Immersion k l s T hk hl hs) hE p = 0 := by
  let F := exteriorC2Immersion k l s T hk hl hs
  let g := pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Model2
      (fun q : HalfCylinder T => TangentSpace (𝓡∂ 2) q) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let b := SecondOrderPre.pointwiseOrthonormalBasisFin2 (𝓡∂ 2) hE p
  let c : TangentSpace (𝓡∂ 2) p ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => WithLp.ofLp v
      invFun := fun v => WithLp.toLp 2 v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a := metricFactor (k : ℝ) (l : ℝ) s (p.1 : ℝ)
  have ha : 0 < a := metricFactor_pos _ _ _ _
    (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hl) hs
  have hm (v w : TangentSpace (𝓡∂ 2) p) :
      inner ℝ v w = a * (c v 0 * c w 0 + c v 1 * c w 1) := by
    change pullbackInner F p v w = _
    have h := FraserSargentImmersionBoundaryGeometry.pullbackInner_eq_metric
      k l s T hk hl hs p v w
    apply h.trans
    change a * (∑ i : Fin 2, (WithLp.ofLp w i) * (WithLp.ofLp v i)) =
      a * (WithLp.ofLp v 0 * WithLp.ofLp w 0 + WithLp.ofLp v 1 * WithLp.ofLp w 1)
    simp only [Fin.sum_univ_two, mul_comm]
  have he0 : c.symm ![1,0] = (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 0 1) := by
    apply c.injective
    ext i
    change _ = WithLp.ofLp (EuclideanSpace.single _ (1 : ℝ) : Model2) i
    fin_cases i <;> simp
  have he1 : c.symm ![0,1] = (show TangentSpace (𝓡∂ 2) p from EuclideanSpace.single 1 1) := by
    apply c.injective
    ext i
    change _ = WithLp.ofLp (EuclideanSpace.single _ (1 : ℝ) : Model2) i
    fin_cases i <;> simp
  have hd : ambientPointwiseSecondFundamentalForm F p (c.symm ![1,0]) (c.symm ![1,0]) +
      ambientPointwiseSecondFundamentalForm F p (c.symm ![0,1]) (c.symm ![0,1]) = 0 := by
    simp only [he0, he1]
    have h := congrArg (fun v : (HigherCodimensionImmersionNormalProjection.tangentImage F p)ᗮ =>
      (v : HigherCodimensionImmersionCoordinates.AmbientN 4))
      (FraserSargentSecondFundamentalForm.pointwiseSecondFundamentalForm_diagonal_sum_eq_zero
        k l s T hk hl hs p)
    exact h
  have ht := ConformalTwoDimensionalTrace.trace_eq_zero b c a ha hm
    (ambientPointwiseSecondFundamentalForm F p) hd
  change meanCurvature b (ambientPointwiseSecondFundamentalForm F p) = 0
  simp only [meanCurvature, traceII, ht, smul_zero]

/-- Minimality is derived, rather than supplied as an input. -/
theorem isMinimalImmersion (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (hE : Module.finrank ℝ Model2 = 2) :
    IsMinimalImmersion (exteriorC2Immersion k l s T hk hl hs) hE :=
  fun p => pointwiseMeanCurvature_eq_zero k l s T hk hl hs hE p

/-- The literal normalized immersion satisfies every standard ExteriorFBMS
field, from positive frequencies and the boundary-root equation. -/
theorem normalizedExteriorFBMS (k l : ℕ) (T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ)) :
    let s := boundaryScale (k : ℝ) (l : ℝ) T
    let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T
      (Nat.cast_ne_zero.mpr hl.ne')).ne'
    HigherCodimensionStandardExteriorFBMS.ExteriorFBMS
      (exteriorC2Immersion k l s T hk.ne' hl.ne' hs) := by
  dsimp only
  let s := boundaryScale (k : ℝ) (l : ℝ) T
  have hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T
    (Nat.cast_ne_zero.mpr hl.ne')).ne'
  refine {
    smooth := exteriorPosition_contMDiff k l s T
    proper := exteriorPosition_isProperMap k l s T hk hl hs hT.le
    surface_dim := by simp
    minimal := ?_
    exterior := FraserSargentImmersionBoundaryGeometry.normalized_exterior k l T hk hl hT
    sphere_preimage := FraserSargentImmersionBoundaryGeometry.normalized_sphere_preimage_iff_boundary
      k l T hk hl hT
    freeBoundary_orthogonal := ?_
    boundary_on_component := FraserSargentImmersionBoundaryGeometry.boundary_on_component T }
  · exact isMinimalImmersion k l s T hk.ne' hl.ne' hs _
  · intro p hp w hw
    exact FraserSargentImmersionBoundaryGeometry.boundary_freeBoundary_orthogonal
      k l T hk.ne' hl hT hroot p hp w hw

/-- For every frequency pair in the article, the boundary root and the
actual exterior free-boundary minimal immersion are constructed together. -/
theorem exists_normalizedExteriorFBMS (k l : ℕ) (hkl : l < k) (hl : 0 < l) :
    ∃ T : ℝ, 0 < T ∧
      (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ) ∧
      let s := boundaryScale (k : ℝ) (l : ℝ) T
      let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T
        (Nat.cast_ne_zero.mpr hl.ne')).ne'
      HigherCodimensionStandardExteriorFBMS.ExteriorFBMS
        (exteriorC2Immersion k l s T (hl.trans hkl).ne' hl.ne' hs) := by
  obtain ⟨T, ⟨hT, hroot⟩, _⟩ :=
    FraserSargentBoundaryRoot.existsUnique_positive_boundary_root (k : ℝ) (l : ℝ)
      (Nat.cast_lt.mpr hkl) (Nat.cast_pos.mpr hl)
  exact ⟨T, hT, hroot, normalizedExteriorFBMS k l T (hl.trans hkl) hl hT hroot⟩

end SteklovLean.FraserSargentMinimality

/-- info: 'SteklovLean.FraserSargentMinimality.pointwiseMeanCurvature_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMinimality.pointwiseMeanCurvature_eq_zero

/-- info: 'SteklovLean.FraserSargentMinimality.isMinimalImmersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMinimality.isMinimalImmersion

/-- info: 'SteklovLean.FraserSargentMinimality.normalizedExteriorFBMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMinimality.normalizedExteriorFBMS

/-- info: 'SteklovLean.FraserSargentMinimality.exists_normalizedExteriorFBMS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentMinimality.exists_normalizedExteriorFBMS
