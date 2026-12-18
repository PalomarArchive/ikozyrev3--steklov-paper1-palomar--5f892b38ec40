module
public import SteklovLean.Palomar.Paper1.BridgeV2.BoundaryMeasure
@[expose] public section
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
namespace Palomar.Paper1.BridgeV2
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  {L : ℕ} (G : V2.Geometry (M := M) L)
  [MeasurableSpace (Boundary (M := M))] [BorelSpace (Boundary (M := M))]

theorem boundary_inclusion_measurePreserving :
    MeasurePreserving (Subtype.val : Boundary (M := M) → M)
      (boundaryMeasure G) (physicalMeasure G) :=
  ⟨(boundary_inclusion_measurableEmbedding (M := M)).measurable, map_boundaryMeasure G⟩

def boundaryRestrictionLp : Lp ℝ 2 (physicalMeasure G) →ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure G) :=
  Lp.compMeasurePreservingₗᵢ ℝ Subtype.val (boundary_inclusion_measurePreserving G)

def boundaryZeroExtend (f : Boundary (M := M) → ℝ) (q : M) : ℝ := by
  classical
  exact if h : q ∈ I.boundary M then f ⟨q, h⟩ else 0

@[simp] theorem boundaryZeroExtend_coe (f : Boundary (M := M) → ℝ) (q : Boundary (M := M)) :
    boundaryZeroExtend f q = f q := by simp [boundaryZeroExtend, q.property]

theorem boundaryZeroExtend_memLp (f : Lp ℝ 2 (boundaryMeasure G)) :
    MemLp (boundaryZeroExtend f) 2 (physicalMeasure G) := by
  rw [← map_boundaryMeasure G]
  apply (boundary_inclusion_measurableEmbedding (M := M)).memLp_map_measure_iff.mpr
  have he : boundaryZeroExtend f ∘ (Subtype.val : Boundary (M := M) → M) = f := by
    funext q
    exact boundaryZeroExtend_coe f q
  rw [he]
  exact Lp.memLp f

theorem boundaryRestrictionLp_surjective : Function.Surjective (boundaryRestrictionLp G) := by
  intro f
  let he := boundaryZeroExtend_memLp G f
  let g : Lp ℝ 2 (physicalMeasure G) := he.toLp (boundaryZeroExtend f)
  refine ⟨g, ?_⟩
  apply Lp.ext
  have hz : g =ᵐ[physicalMeasure G] boundaryZeroExtend f := he.coeFn_toLp
  have hmap : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure G),
      g q = boundaryZeroExtend f q := by rwa [map_boundaryMeasure G]
  have hres := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hmap
  filter_upwards [Lp.coeFn_compMeasurePreserving g (boundary_inclusion_measurePreserving G), hres]
    with q hq heq
  exact hq.trans (heq.trans (boundaryZeroExtend_coe f q))

def boundaryL2Equiv : Lp ℝ 2 (physicalMeasure G) ≃ₗᵢ[ℝ] Lp ℝ 2 (boundaryMeasure G) :=
  LinearIsometryEquiv.ofSurjective (boundaryRestrictionLp G) (boundaryRestrictionLp_surjective G)

theorem boundaryL2Equiv_coe (f : Lp ℝ 2 (physicalMeasure G)) :
    boundaryL2Equiv G f =ᵐ[boundaryMeasure G] (fun q : Boundary (M := M) ↦ f q) :=
  Lp.coeFn_compMeasurePreserving f (boundary_inclusion_measurePreserving G)

theorem boundaryL2Equiv_zeroExtend (f : Lp ℝ 2 (boundaryMeasure G)) :
    boundaryL2Equiv G ((boundaryZeroExtend_memLp G f).toLp (boundaryZeroExtend f)) = f := by
  apply Lp.ext
  have hmap : ∀ᵐ q ∂Measure.map (Subtype.val : Boundary (M := M) → M) (boundaryMeasure G),
      ((boundaryZeroExtend_memLp G f).toLp (boundaryZeroExtend f)) q = boundaryZeroExtend f q := by
    rw [map_boundaryMeasure G]
    exact (boundaryZeroExtend_memLp G f).coeFn_toLp
  have hres := ae_of_ae_map
    (boundary_inclusion_measurableEmbedding (M := M)).measurable.aemeasurable hmap
  filter_upwards [boundaryL2Equiv_coe G ((boundaryZeroExtend_memLp G f).toLp (boundaryZeroExtend f)),
    hres] with q hq heq
  exact hq.trans (heq.trans (boundaryZeroExtend_coe f q))

theorem boundaryL2Equiv_symm_coe (f : Lp ℝ 2 (boundaryMeasure G)) :
    (boundaryL2Equiv G).symm f =ᵐ[physicalMeasure G] boundaryZeroExtend f := by
  have hh : (boundaryL2Equiv G).symm f =
      (boundaryZeroExtend_memLp G f).toLp (boundaryZeroExtend f) := by
    apply (boundaryL2Equiv G).injective
    rw [LinearIsometryEquiv.apply_symm_apply, boundaryL2Equiv_zeroExtend]
  rw [hh]
  exact (boundaryZeroExtend_memLp G f).coeFn_toLp

end Palomar.Paper1.BridgeV2

