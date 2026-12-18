module

public import SteklovLean.RiemannianFixedZeroTracePoissonGreen
public import SteklovLean.RiemannianBoundaryPieceL2

@[expose] public section

/-!
# Physical boundary pieces of the Poisson conormal

The local conormal retained by `PoissonGreenConormalData` lives first in a
genuine boundary parameter.  On every compact physical boundary piece in that
chart, the intrinsic length measure and the proved chart isometry turn it into
an actual physical `L²` class.  Its representative is exactly the original
Green conormal composed with the physical boundary coordinate.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFixedZeroTracePoissonPiece

open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open HalfSpaceW22Extension
open RiemannianFixedZeroTraceConormal RiemannianFixedZeroTracePoissonGreen
open RiemannianBoundaryLengthMeasure RiemannianBoundaryPieceL2
open RiemannianGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] in
/-- Every compact physical boundary piece inside the chart carries the local
Green conormal as a genuine `L²` class for the canonical intrinsic boundary
measure.  No overlap compatibility is assumed in this transport step. -/
theorem exists_physical_piece
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : BoundaryInteriorAtlas.CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    (c : M) (z : E) (hz : z ∈ frontier (range (I e)))
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.toRiemannianMetric⟩
        let _ : IsContinuousRiemannianBundle E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        let _ : IsContMDiffRiemannianBundle (I e) 1 E
            (fun p : M ↦ TangentSpace (I e) p) :=
          ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
        PoissonGreenConormalData e c z S ρ G v J z₀ s)
    {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (chartAt (EuclideanHalfSpace 2) c).source)
    (hKb : K ⊆ (I e).boundary M) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict K),
      (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict K]
        reading e c z D.Q ∘ boundaryCoordinate e z c := by
  let instMetric : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.toRiemannianMetric⟩
  let instContinuous : IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let instContDiff : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  dsimp only at D ⊢
  let T := boundaryCoordinate e z c '' K
  have hT : IsCompact T :=
    FullChartPhysicalBoundaryMeasure.isCompact_coordinate_image e z c hK hKc
  have hTD : T ⊆ parameterDomain e z c := by
    rintro _ ⟨p, hp, rfl⟩
    exact boundaryCoordinate_mem_domain e z c hz (hKc hp) (hKb hp)
  have hline : MemLp (reading e c z D.Q) 2 (volume.restrict T) :=
    D.reading_memLp T hT hTD
  have hlength : MemLp (reading e c z D.Q) 2 (lengthMeasure e z c g T) :=
    (memLp_lengthMeasure_iff e z c g hz hT hTD).2 hline
  let q : Lp ℝ 2 (lengthMeasure e z c g T) := hlength.toLp (reading e c z D.Q)
  let w := pieceEquiv e C g hboundary z c hz hK hKc hKb q
  refine ⟨w, ?_⟩
  exact pieceEquiv_rep e C g hboundary z c hz hK hKc hKb q hlength.coeFn_toLp

end SteklovLean.RiemannianFixedZeroTracePoissonPiece

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonPiece.exists_physical_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonPiece.exists_physical_piece
