module

public import SteklovLean.Palomar.Paper1.Bridge.BoundaryMeasure

@[expose] public section

/-! Actual restriction to the physical boundary, with zero extension as inverse. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.Bridge
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  (S : Surface M)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem boundary_inclusion_measurePreserving :
    MeasurePreserving (Subtype.val : Boundary (M := M) → M)
      (boundaryMeasure S) (physicalMeasure S) :=
  ⟨(boundary_inclusion_measurableEmbedding (M := M)).measurable, map_boundaryMeasure S⟩

def boundaryRestrictionLp : Lp ℝ 2 (physicalMeasure S) →ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure S) :=
  Lp.compMeasurePreservingₗᵢ ℝ Subtype.val (boundary_inclusion_measurePreserving S)

def boundaryZeroExtend (f : Boundary (M := M) → ℝ) (q : M) : ℝ := by
  classical
  exact if h : q ∈ I.boundary M then f ⟨q, h⟩ else 0

@[simp] theorem boundaryZeroExtend_coe (f : Boundary (M := M) → ℝ) (q : Boundary (M := M)) :
    boundaryZeroExtend f q = f q := by simp [boundaryZeroExtend, q.property]

theorem boundaryZeroExtend_memLp (f : Lp ℝ 2 (boundaryMeasure S)) :
    MemLp (boundaryZeroExtend f) 2 (physicalMeasure S) := by
  rw [← map_boundaryMeasure S]
  apply (boundary_inclusion_measurableEmbedding (M := M)).memLp_map_measure_iff.mpr
  have he : boundaryZeroExtend f ∘ (Subtype.val : Boundary (M := M) → M) = f := by
    funext q
    exact boundaryZeroExtend_coe f q
  rw [he]
  exact Lp.memLp f

theorem boundaryRestrictionLp_surjective : Function.Surjective (boundaryRestrictionLp S) := by
  intro f
  let he := boundaryZeroExtend_memLp S f
  let g : Lp ℝ 2 (physicalMeasure S) := he.toLp (boundaryZeroExtend f)
  refine ⟨g, ?_⟩
  apply Lp.ext
  have hz : g =ᵐ[physicalMeasure S] boundaryZeroExtend f := he.coeFn_toLp
  have hmap : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure S),
      g q = boundaryZeroExtend f q := by rwa [map_boundaryMeasure S]
  have hres := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hmap
  filter_upwards [Lp.coeFn_compMeasurePreserving g (boundary_inclusion_measurePreserving S), hres]
    with q hq heq
  exact hq.trans (heq.trans (boundaryZeroExtend_coe f q))

def boundaryL2Equiv : Lp ℝ 2 (physicalMeasure S) ≃ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure S) :=
  LinearIsometryEquiv.ofSurjective (boundaryRestrictionLp S) (boundaryRestrictionLp_surjective S)

theorem boundaryL2Equiv_coe (f : Lp ℝ 2 (physicalMeasure S)) :
    boundaryL2Equiv S f =ᵐ[boundaryMeasure S] (fun q : Boundary (M := M) ↦ f q) :=
  Lp.coeFn_compMeasurePreserving f (boundary_inclusion_measurePreserving S)

theorem boundaryL2Equiv_zeroExtend (f : Lp ℝ 2 (boundaryMeasure S)) :
    boundaryL2Equiv S ((boundaryZeroExtend_memLp S f).toLp (boundaryZeroExtend f)) = f := by
  apply Lp.ext
  have hmap : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure S),
      ((boundaryZeroExtend_memLp S f).toLp (boundaryZeroExtend f)) q = boundaryZeroExtend f q := by
    rw [map_boundaryMeasure S]
    exact (boundaryZeroExtend_memLp S f).coeFn_toLp
  have hres := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hmap
  filter_upwards [boundaryL2Equiv_coe S ((boundaryZeroExtend_memLp S f).toLp (boundaryZeroExtend f)),
    hres] with q hq heq
  exact hq.trans (heq.trans (boundaryZeroExtend_coe f q))

theorem boundaryL2Equiv_symm_coe (f : Lp ℝ 2 (boundaryMeasure S)) :
    (boundaryL2Equiv S).symm f =ᵐ[physicalMeasure S] boundaryZeroExtend f := by
  have hh : (boundaryL2Equiv S).symm f =
      (boundaryZeroExtend_memLp S f).toLp (boundaryZeroExtend f) := by
    apply (boundaryL2Equiv S).injective
    rw [LinearIsometryEquiv.apply_symm_apply, boundaryL2Equiv_zeroExtend]
  rw [hh]
  exact (boundaryZeroExtend_memLp S f).coeFn_toLp

end Palomar.Paper1.Bridge

/-- info: 'Palomar.Paper1.Bridge.boundaryL2Equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Palomar.Paper1.Bridge.boundaryL2Equiv

