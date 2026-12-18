module

public import SteklovLean.FraserSargentLocalThickening
public import SteklovLean.HigherCodimensionStandardExteriorFBMS

@[expose] public section

/-! # Actual induced metric and boundary geometry of Fraser–Sargent

The constructed C2 immersion is connected to the inherited geometric metric
and conormal APIs, retaining the literal standard half-cylinder source.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.FraserSargentImmersionBoundaryGeometry
open FraserSargentHalfCylinderCharts FraserSargentProperEmbedding
open FraserSargentParametrization FraserSargentManifoldDifferential FraserSargentLocalThickening
open HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric
open HigherCodimensionImmersionChartConormal HigherCodimensionStandardExteriorFBMS

/-- The inherited actual pullback metric reads the derived conformal tensor. -/
theorem pullbackInner_eq_metric (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T)
    (v w : FraserSargentHalfCylinderCharts.Model2) :
    pullbackInner (exteriorC2Immersion k l s T hk hl hs) q v w =
      metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ) * inner ℝ v w := by
  have h := pullbackInner_apply (exteriorC2Immersion k l s T hk hl hs) q
    (show TangentSpace (𝓡∂ 2) q from v) (show TangentSpace (𝓡∂ 2) q from w)
  exact h.trans (inner_mvfderiv_position_eq_metric k l s T q v w)

/-- At the centre, genuine tangent chart axes are the standard model basis. -/
theorem axis_self (T : ℝ) (q : HalfCylinder T) (i : Fin 2) :
    axis (I := 𝓡∂ 2) standardBasis q i q = standardBasis i := by
  unfold axis
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source _ q)]
  exact (tangentBundleCore (𝓡∂ 2) (HalfCylinder T)).coordChange_self
    (achart (EuclideanHalfSpace 2) q) q (mem_chart_source _ q) (standardBasis i)

/-- All actual induced Gram coefficients of the centred chart frame. -/
theorem metricCoeff_self (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) (i j : Fin 2) :
    metricCoeff (exteriorC2Immersion k l s T hk hl hs) standardBasis q i j q =
      if i = j then metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ) else 0 := by
  unfold metricCoeff
  rw [axis_self, axis_self]
  change pullbackInner (exteriorC2Immersion k l s T hk hl hs) q
    (standardBasis i) (standardBasis j) = _
  rw [pullbackInner_eq_metric]
  fin_cases i <;> fin_cases j <;>
    simp [standardBasis, FullChartAffineWeakJet.halfSpaceBasis,
      EuclideanSpace.basisFun_apply, PiLp.inner_apply]

/-- The induced orthogonal correction vanishes in the centred conformal frame. -/
theorem correction_self_eq_zero (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    correction (exteriorC2Immersion k l s T hk hl hs) standardBasis q q = 0 := by
  unfold correction
  rw [metricCoeff_self, metricCoeff_self]
  simp

/-- The actual conormal normalization uses the derived cylinder factor. -/
theorem normalEnergy_self (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    normalEnergy (exteriorC2Immersion k l s T hk hl hs) standardBasis q q =
      metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ) := by
  unfold normalEnergy
  rw [metricCoeff_self, metricCoeff_self, metricCoeff_self]
  simp

/-- The actual unit metric conormal is the negative first axis normalized
by the square root of the induced metric factor. -/
theorem conormal_self (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    conormal (exteriorC2Immersion k l s T hk hl hs) standardBasis q q =
      (-(Real.sqrt (metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ)))⁻¹) • standardBasis 0 := by
  unfold conormal normalScale rawConormal
  rw [normalEnergy_self, correction_self_eq_zero, axis_self, axis_self]
  change (Real.sqrt (metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ)))⁻¹ •
    (-standardBasis 0 + (0 : ℝ) • standardBasis 1) =
      (-(Real.sqrt (metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ)))⁻¹) • standardBasis 0
  simp

/-- Ambient reading of the actual geometric conormal of the C² immersion. -/
theorem ambientDifferential_conormal (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) (q : HalfCylinder T) :
    ambientDifferential (exteriorC2Immersion k l s T hk hl hs) q
      (conormal (exteriorC2Immersion k l s T hk hl hs) standardBasis q q) =
      (-(Real.sqrt (metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ)))⁻¹) •
        timeVector (k : ℝ) (l : ℝ) s (q.1 : ℝ) (extChartAt (𝓡∂ 2) q q 1) := by
  have h := mvfderiv_position_apply k l s T q (standardBasis 0)
  have ht : ambientDifferential (exteriorC2Immersion k l s T hk hl hs) q
      (standardBasis 0) = timeVector (k : ℝ) (l : ℝ) s (q.1 : ℝ)
        (extChartAt (𝓡∂ 2) q q 1) := by
    simpa [ambientDifferential, exteriorC2Immersion, standardBasis, FullChartAffineWeakJet.halfSpaceBasis,
      EuclideanSpace.basisFun_apply] using h
  let a : ℝ := (-(Real.sqrt (metricFactor (k : ℝ) (l : ℝ) s (q.1 : ℝ)))⁻¹)
  have h0 := congrArg (fun v : TangentSpace (𝓡∂ 2) q ↦
    ambientDifferential (exteriorC2Immersion k l s T hk hl hs) q v)
      (conormal_self k l s T hk hl hs q)
  have h1 := (ambientDifferential (exteriorC2Immersion k l s T hk hl hs) q).map_smul a
    (show TangentSpace (𝓡∂ 2) q from standardBasis 0)
  exact h0.trans (h1.trans (congrArg (fun z : Ambient ↦ a • z) ht))

/-- The actual global position read at the centre of its chosen chart. -/
theorem position_extChartCentre (k l : ℕ) (s T : ℝ) (q : HalfCylinder T) :
    exteriorPosition k l s T q = position (k : ℝ) (l : ℝ) s (q.1 : ℝ)
      (extChartAt (𝓡∂ 2) q q 1) := by
  let a := (exists_boundaryChart T q).choose
  have h := exteriorPosition_boundaryChart_symm k l s T a (boundaryChart T a q)
  rw [(boundaryChart T a).left_inv (exists_boundaryChart T q).choose_spec] at h
  change exteriorPosition k l s T q = position (k : ℝ) (l : ℝ) s
    (T+((q.1 : ℝ)-T)) (extChartAt (𝓡∂ 2) q q 1) at h
  simpa only [add_sub_cancel] using h

/-- Exact inward radial sign for the actual geometric conormal at the
normalized exterior boundary. -/
theorem boundary_conormal_eq_neg_position (k l : ℕ) (T : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ))
    (q : HalfCylinder T) (hq : (𝓡∂ 2).IsBoundaryPoint q) :
    let s := boundaryScale (k : ℝ) (l : ℝ) T
    let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T
      (by exact_mod_cast hl.ne')).ne'
    let F := exteriorC2Immersion k l s T hk hl.ne' hs
    ambientDifferential F q (conormal F standardBasis q q) = -F.toFun q := by
  dsimp only
  rw [ambientDifferential_conormal]
  have ht := (isBoundaryPoint_iff T q).mp hq
  change _ = -exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q
  rw [position_extChartCentre, ht]
  simpa only [inv_neg] using normalized_conormal_eq_neg_position (k : ℝ) (l : ℝ) T
    (extChartAt (𝓡∂ 2) q q 1) (Nat.cast_pos.mpr hl) hT hroot

/-- Free-boundary orthogonality is derived for the actual induced unit
conormal, not a separately supplied formal time vector. -/
theorem boundary_freeBoundary_orthogonal (k l : ℕ) (T : ℝ)
    (hk : k ≠ 0) (hl : 0 < l) (hT : 0 < T)
    (hroot : (k : ℝ)*Real.tanh ((l : ℝ)*T)*Real.tanh ((k : ℝ)*T) = (l : ℝ))
    (q : HalfCylinder T) (hq : (𝓡∂ 2).IsBoundaryPoint q) (w : Ambient)
    (hw : inner ℝ (exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q) w = 0) :
    let s := boundaryScale (k : ℝ) (l : ℝ) T
    let hs : s ≠ 0 := (boundaryScale_pos (k : ℝ) (l : ℝ) T
      (by exact_mod_cast hl.ne')).ne'
    let F := exteriorC2Immersion k l s T hk hl.ne' hs
    inner ℝ (ambientDifferential F q (conormal F standardBasis q q)) w = 0 := by
  dsimp only
  rw [boundary_conormal_eq_neg_position k l T hk hl hT hroot q hq, inner_neg_left]
  exact neg_eq_zero.mpr hw

/-- The exact sphere preimage is the standard manifold boundary, not just
an independently named initial coordinate circle. -/
theorem normalized_sphere_preimage_iff_boundary (k l : ℕ) (T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T) (q : HalfCylinder T) :
    ‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ = 1 ↔
      q ∈ (𝓡∂ 2).boundary (HalfCylinder T) := by
  change _ ↔ (𝓡∂ 2).IsBoundaryPoint q
  exact (exteriorPosition_exterior_sphere k l T hk hl hT q).2.trans
    (isBoundaryPoint_iff T q).symm

/-- The actual normalized half-cylinder lies in the exterior of the unit ball. -/
theorem normalized_exterior (k l : ℕ) (T : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hT : 0 < T) (q : HalfCylinder T) :
    1 ≤ ‖exteriorPosition k l (boundaryScale (k : ℝ) (l : ℝ) T) T q‖ :=
  (exteriorPosition_exterior_sphere k l T hk hl hT q).1

/-- Every component of the actual half-cylinder meets its genuine boundary. -/
theorem boundary_on_component (T : ℝ) (q : HalfCylinder T) :
    ∃ r ∈ connectedComponent q, r ∈ (𝓡∂ 2).boundary (HalfCylinder T) := by
  let : PreconnectedSpace (Set.Ici T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  have : PreconnectedSpace (HalfCylinder T) := inferInstance
  let r : HalfCylinder T := (⟨T, by exact le_refl T⟩, q.2)
  refine ⟨r, ?_, ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · change (𝓡∂ 2).IsBoundaryPoint r
    exact (isBoundaryPoint_iff T _).mpr rfl

end SteklovLean.FraserSargentImmersionBoundaryGeometry

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.pullbackInner_eq_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.pullbackInner_eq_metric

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.axis_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.axis_self

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.metricCoeff_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.metricCoeff_self

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.correction_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.correction_self_eq_zero

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.normalEnergy_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.normalEnergy_self

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.conormal_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.conormal_self

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.ambientDifferential_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.ambientDifferential_conormal

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.position_extChartCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.position_extChartCentre

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_conormal_eq_neg_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_conormal_eq_neg_position

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_freeBoundary_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_freeBoundary_orthogonal

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.normalized_sphere_preimage_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.normalized_sphere_preimage_iff_boundary

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.normalized_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.normalized_exterior

/-- info: 'SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_on_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImmersionBoundaryGeometry.boundary_on_component
