module

public import SteklovLean.SmoothHomeomorphTransport
public import SteklovLean.FraserSargentImmersionBoundaryGeometry
public import SteklovLean.FraserSargentPhysicalBoundaryL2

@[expose] public section

/-! # The literal embedded Fraser–Sargent exterior surface as a smooth manifold

The carrier is the actual ambient range with its existing Euclidean subspace
topology. Charts and smoothness are derived from the proved proper embedding.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Bundle Manifold Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace SteklovLean.FraserSargentImageManifold
open FraserSargentProperEmbedding FraserSargentParametrization
open FraserSargentHalfCylinderCharts FraserSargentLocalThickening
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric
open HigherCodimensionImmersionPullbackMetric

/-- The actual surface, including its initial circle, with ambient subspace topology. -/
abbrev Surface (k l : ℕ) (s T : ℝ) := Set.range (exteriorPosition k l s T)

variable (k l : ℕ) (s T : ℝ) [Fact (0 < k)] [Fact (0 < l)] [Fact (s ≠ 0)]
  [Fact (0 < T)] [Fact (k.Coprime l)]

def homeomorph : HalfCylinder T ≃ₜ Surface k l s T :=
  exteriorHomeomorph k l s T Fact.out Fact.out Fact.out Fact.out Fact.out

instance surfaceChartedSpace : ChartedSpace (EuclideanHalfSpace 2) (Surface k l s T) :=
  SmoothHomeomorphTransport.chartedSpace (homeomorph k l s T)

instance surfaceIsManifold : IsManifold (𝓡∂ 2) ∞ (Surface k l s T) :=
  SmoothHomeomorphTransport.isManifold (homeomorph k l s T) (𝓡∂ 2) ∞

/-- The full quotient half-cylinder and the literal ambient image are diffeomorphic. -/
def diffeomorph : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (HalfCylinder T) (Surface k l s T) ∞ :=
  SmoothHomeomorphTransport.diffeomorph (homeomorph k l s T) (𝓡∂ 2) ∞

theorem homeomorph_apply (q : HalfCylinder T) :
    (homeomorph k l s T q : Ambient) = exteriorPosition k l s T q := rfl

theorem inclusion_eq_comp : (Subtype.val : Surface k l s T → Ambient) =
    exteriorPosition k l s T ∘ (homeomorph k l s T).symm := by
  funext y
  exact congrArg Subtype.val ((homeomorph k l s T).apply_symm_apply y).symm

/-- The literal ambient inclusion, not merely the parameter map, is smooth. -/
theorem inclusion_contMDiff :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Ambient) ∞ (Subtype.val : Surface k l s T → Ambient) := by
  rw [inclusion_eq_comp]
  exact (exteriorPosition_contMDiff k l s T).comp
    (SmoothHomeomorphTransport.contMDiff_symm (homeomorph k l s T) (𝓡∂ 2) ∞)

/-- Boundary points of the true image are exactly the image of the initial circle. -/
theorem isBoundaryPoint_iff (y : Surface k l s T) :
    (𝓡∂ 2).IsBoundaryPoint y ↔ (((homeomorph k l s T).symm y).1 : ℝ) = T := by
  have hh := SmoothHomeomorphTransport.isBoundaryPoint_iff (homeomorph k l s T) (𝓡∂ 2)
    ((homeomorph k l s T).symm y)
  rw [(homeomorph k l s T).apply_symm_apply] at hh
  exact hh.trans (FraserSargentHalfCylinderCharts.isBoundaryPoint_iff T _)

/-- Inclusion is a genuine C² immersion, by its transported proved local
normal forms. Differential injectivity alone is not used as a substitute. -/
def inclusionC2Immersion : C2Immersion 4 (M := Surface k l s T) (𝓡∂ 2) where
  toFun := Subtype.val
  isImmersion := by
    rw [inclusion_eq_comp]
    exact SmoothHomeomorphTransport.isImmersion_comp_symm (homeomorph k l s T) (𝓡∂ 2)
      𝓘(ℝ, Ambient) 2 (exteriorPosition k l s T)
      (exteriorPosition_isImmersion k l s T (Nat.ne_of_gt Fact.out) (Nat.ne_of_gt Fact.out) Fact.out)

/-- The true differential of inclusion is the original immersion differential
in the unchanged preferred coordinates. -/
theorem mfderiv_inclusion (y : Surface k l s T) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (Subtype.val : Surface k l s T → Ambient) y =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) (exteriorPosition k l s T) ((homeomorph k l s T).symm y) := by
  rw [inclusion_eq_comp,mfderiv_comp y
    ((exteriorPosition_contMDiff k l s T).mdifferentiableAt (by simp))
    ((SmoothHomeomorphTransport.contMDiff_symm (homeomorph k l s T) (𝓡∂ 2) ∞).mdifferentiableAt (by simp)),
    SmoothHomeomorphTransport.mfderiv_symm_eq_id]
  exact ContinuousLinearMap.comp_id _

/-- The original induced tensor is now the actual inclusion-induced tensor
of the ambient image, with no supplied isometry premise. -/
theorem pullbackInner_inclusion (y : Surface k l s T) (v w : Model2) :
    pullbackInner (inclusionC2Immersion k l s T) y v w =
      pullbackInner (exteriorC2Immersion k l s T (Nat.ne_of_gt Fact.out)
        (Nat.ne_of_gt Fact.out) Fact.out) ((homeomorph k l s T).symm y) v w := by
  change inner ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) Subtype.val y v)
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, Ambient) Subtype.val y w) = _
  rw [mfderiv_inclusion]
  rfl

/-- The metric on the image is induced by the literal ambient inclusion. -/
def metric := smoothPullbackContMDiffRiemannianMetric (inclusionC2Immersion k l s T)
  (inclusion_contMDiff k l s T)

/-- Pointwise equality with the original full tensor, in transported coordinates. -/
theorem metric_inner_eq (y : Surface k l s T) (v w : Model2) :
    (metric k l s T).inner y v w =
      (FraserSargentIntrinsicEnd.metric k l s T (Nat.ne_of_gt Fact.out)
        (Nat.ne_of_gt Fact.out) Fact.out).inner ((homeomorph k l s T).symm y) v w :=
  pullbackInner_inclusion k l s T y v w

/-- The actual manifold boundary is exactly the image of the old physical boundary. -/
theorem boundary_eq_image : (𝓡∂ 2).boundary (Surface k l s T) =
    homeomorph k l s T '' (𝓡∂ 2).boundary (HalfCylinder T) := by
  ext y
  constructor
  · intro hy
    refine ⟨(homeomorph k l s T).symm y, ?_, (homeomorph k l s T).apply_symm_apply y⟩
    exact (FraserSargentHalfCylinderCharts.isBoundaryPoint_iff T _).mpr
      ((isBoundaryPoint_iff k l s T y).mp hy)
  · rintro ⟨q,hq,rfl⟩
    exact (isBoundaryPoint_iff k l s T _).mpr (by
      rw [(homeomorph k l s T).symm_apply_apply]
      exact (FraserSargentHalfCylinderCharts.isBoundaryPoint_iff T q).mp hq)

/-- Compactness of the true image boundary, without an assumed boundary cover. -/
theorem isCompact_boundary : IsCompact ((𝓡∂ 2).boundary (Surface k l s T)) := by
  rw [boundary_eq_image]
  exact (FraserSargentPhysicalBoundaryL2.isCompact_boundary T).image (homeomorph k l s T).continuous

instance surfaceNonempty : Nonempty (Surface k l s T) :=
  ⟨homeomorph k l s T (⟨T,by change T ≤ T; exact le_rfl⟩,0)⟩

/-- The actual ambient surface is closed, derived from the proper source embedding. -/
theorem isClosed_surface : IsClosed (Surface k l s T : Set Ambient) :=
  (exteriorPosition_isClosedEmbedding k l s T Fact.out Fact.out Fact.out Fact.out Fact.out).isClosed_range

/-- The smooth inclusion is also the actual closed topological embedding. -/
theorem inclusion_isClosedEmbedding : IsClosedEmbedding (Subtype.val : Surface k l s T → Ambient) :=
  (isClosed_surface k l s T).isClosedEmbedding_subtypeVal

/-- Properness belongs to the actual inclusion on the image carrier. -/
theorem inclusion_isProperMap : IsProperMap (Subtype.val : Surface k l s T → Ambient) :=
  (inclusion_isClosedEmbedding k l s T).isProperMap

end SteklovLean.FraserSargentImageManifold

/-- info: 'SteklovLean.FraserSargentImageManifold.surfaceChartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.surfaceChartedSpace

/-- info: 'SteklovLean.FraserSargentImageManifold.surfaceIsManifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.surfaceIsManifold

/-- info: 'SteklovLean.FraserSargentImageManifold.diffeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.diffeomorph

/-- info: 'SteklovLean.FraserSargentImageManifold.inclusion_eq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.inclusion_eq_comp

/-- info: 'SteklovLean.FraserSargentImageManifold.inclusion_contMDiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.inclusion_contMDiff

/-- info: 'SteklovLean.FraserSargentImageManifold.isBoundaryPoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.isBoundaryPoint_iff

/-- info: 'SteklovLean.FraserSargentImageManifold.inclusionC2Immersion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.inclusionC2Immersion

/-- info: 'SteklovLean.FraserSargentImageManifold.mfderiv_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.mfderiv_inclusion

/-- info: 'SteklovLean.FraserSargentImageManifold.pullbackInner_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.pullbackInner_inclusion

/-- info: 'SteklovLean.FraserSargentImageManifold.metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.metric

/-- info: 'SteklovLean.FraserSargentImageManifold.metric_inner_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.metric_inner_eq

/-- info: 'SteklovLean.FraserSargentImageManifold.boundary_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.boundary_eq_image

/-- info: 'SteklovLean.FraserSargentImageManifold.isCompact_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.isCompact_boundary

/-- info: 'SteklovLean.FraserSargentImageManifold.isClosed_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.isClosed_surface

/-- info: 'SteklovLean.FraserSargentImageManifold.inclusion_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.inclusion_isClosedEmbedding

/-- info: 'SteklovLean.FraserSargentImageManifold.inclusion_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentImageManifold.inclusion_isProperMap
