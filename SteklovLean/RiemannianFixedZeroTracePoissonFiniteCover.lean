module

public import SteklovLean.RiemannianFixedZeroTracePoissonPiece
public import SteklovLean.RiemannianRobinRellichCover
public import SteklovLean.FullChartGlobalBoundaryMeasure

@[expose] public section

/-!
# A finite physical cover carrying Poisson conormals

Compactness of the boundary turns the pointwise Green packages into finitely
many genuine chart pieces.  The reused intrinsic Rellich-cover construction
shrinks every compact chart buffer into the unit region of its selected Green
package.  Each compact boundary core then carries the exact local conormal as
an `L²` class for the canonical physical boundary measure.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open HalfSpaceW22Extension
open AffineHaarWeakTransport
open RiemannianFixedZeroTraceConormal RiemannianFixedZeroTracePoissonGreen
open RiemannianFixedZeroTracePoissonPiece RiemannianGlobalBoundaryMeasure
open FullChartGlobalBoundaryMeasure
open OriginalRobinFixedH2Regularity
open OriginalRobinRellichCover (point)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e

/-- A pointwise family of physical Poisson Green packages admits a finite
boundary cover whose full compact buffers stay inside the corresponding
Green regions.  Every compact boundary core simultaneously receives the
literal local conormal as a physical `L²` class. -/
theorem exists_finite_physical_cover
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      (v : Point (M := M) e → CoordinatePlane → ℝ)
      (J : Point (M := M) e → Fin 2 → CoordinatePlane → ℝ)
      (z₀ : Point (M := M) e → CoordinatePlane)
      (s : Point (M := M) e → ℝ)
      (_hz₀ : ∀ p, z₀ p =
        (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate)
      (D : ∀ p, PoissonGreenConormalData e p.chart p.coordinate S ρ G
        (v p) (J p) (z₀ p) (s p)),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        (∀ i y, y ∈ (P i).buffer →
          (affine (coordinateFrame e)
            (-coordinateFrame e (point e C (P i)).coordinate)) y ∈
              (D (point e C (P i))).U) ∧
        ∀ i,
          let q := point e C (P i)
          ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
              (coreBoundary e C (P i))),
            (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                (coreBoundary e C (P i))]
              reading e q.chart q.coordinate (D q).Q ∘
                boundaryCoordinate e q.coordinate q.chart := by
  intro instMetric instContinuous instContDiff S ρ G v J z₀ s _hz₀ D
  let O : Point (M := M) e → Set CoordinatePlane := fun p ↦ (D p).U
  have hO (p : Point (M := M) e) : IsOpen (O p) := (D p).U_open
  have hcenter (p : Point (M := M) e) :
      (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate ∈ O p := by
    rw [← _hz₀ p]
    exact (D p).center_mem_U
  obtain ⟨N, P, _err, hcover, _hcut, _herr, _hclose, _hsmall, hinside⟩ :=
    RiemannianRobinRellichCover.exists_finite_cover e g C hboundary O hO hcenter
  refine ⟨N, P, hcover, hinside, ?_⟩
  intro i
  let q := point e C (P i)
  have hKc : coreBoundary e C (P i) ⊆
      (chartAt (EuclideanHalfSpace 2) q.chart).source := by
    simpa only [q, point] using coreBoundary_subset_source e C (P i)
  exact exists_physical_piece e g C hboundary q.chart q.coordinate q.in_frontier
    (D q) (isCompact_coreBoundary e C (P i)) hKc inter_subset_right

/-- The same finite selection retains the small-coefficient Rellich data
already produced by `RiemannianRobinRellichCover.exists_finite_cover`.
Keeping these witnesses avoids reselecting a second cover when the local
physical conormals are estimated. -/
theorem exists_finite_physical_rellich_cover
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      (v : Point (M := M) e → CoordinatePlane → ℝ)
      (J : Point (M := M) e → Fin 2 → CoordinatePlane → ℝ)
      (z₀ : Point (M := M) e → CoordinatePlane)
      (s : Point (M := M) e → ℝ)
      (_hz₀ : ∀ p, z₀ p =
        (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate)
      (D : ∀ p, PoissonGreenConormalData e p.chart p.coordinate S ρ G
        (v p) (J p) (z₀ p) (s p)),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C) (err : Fin N → ℝ),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
        (∀ i, 0 ≤ err i) ∧
        (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
          ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
              e C (P i) y k l -
            RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
              e C (P i) k l‖ ≤ err i) ∧
        (∀ i,
          WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
                e C (P i)) * err i) ≤ 1 / 2) ∧
        (∀ i y, y ∈ (P i).buffer →
          (affine (coordinateFrame e)
            (-coordinateFrame e (point e C (P i)).coordinate)) y ∈
              (D (point e C (P i))).U) ∧
        ∀ i,
          let q := point e C (P i)
          ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
              (coreBoundary e C (P i))),
            (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                (coreBoundary e C (P i))]
              reading e q.chart q.coordinate (D q).Q ∘
                boundaryCoordinate e q.coordinate q.chart := by
  intro instMetric instContinuous instContDiff S ρ G v J z₀ s _hz₀ D
  let O : Point (M := M) e → Set CoordinatePlane := fun p ↦ (D p).U
  have hO (p : Point (M := M) e) : IsOpen (O p) := (D p).U_open
  have hcenter (p : Point (M := M) e) :
      (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate ∈ O p := by
    rw [← _hz₀ p]
    exact (D p).center_mem_U
  obtain ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, hinside⟩ :=
    RiemannianRobinRellichCover.exists_finite_cover e g C hboundary O hO hcenter
  refine ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, hinside, ?_⟩
  intro i
  let q := point e C (P i)
  have hKc : coreBoundary e C (P i) ⊆
      (chartAt (EuclideanHalfSpace 2) q.chart).source := by
    simpa only [q, point] using coreBoundary_subset_source e C (P i)
  exact exists_physical_piece e g C hboundary q.chart q.coordinate q.in_frontier
    (D q) (isCompact_coreBoundary e C (P i)) hKc inter_subset_right

/-- The public propositional, pointwise Green conclusion can be selected
simultaneously and reduced to finitely many physical pieces.  The witnesses
retained on each selected patch include the positive radius, the full Green
packet, its buffer containment, and its exact physical `L²` representative. -/
theorem exists_finite_physical_cover_of_pointwise
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      (v : Point (M := M) e → CoordinatePlane → ℝ)
      (J : Point (M := M) e → Fin 2 → CoordinatePlane → ℝ)
      (z₀ : Point (M := M) e → CoordinatePlane)
      (_hz₀ : ∀ p, z₀ p =
        (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate)
      (_hlocal : ∀ p, ∃ s : ℝ, 0 < s ∧
        PoissonGreenConormalOn e p.chart p.coordinate S ρ G
          (v p) (J p) (z₀ p) s),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        ∀ i,
          let q := point e C (P i)
          ∃ (s : ℝ), 0 < s ∧
            ∃ D : PoissonGreenConormalData e q.chart q.coordinate S ρ G
                (v q) (J q) (z₀ q) s,
              (∀ y, y ∈ (P i).buffer →
                (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) y ∈ D.U) ∧
              ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
                  (coreBoundary e C (P i))),
                (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                    (coreBoundary e C (P i))]
                  reading e q.chart q.coordinate D.Q ∘
                    boundaryCoordinate e q.coordinate q.chart := by
  intro instMetric instContinuous instContDiff S ρ G v J z₀ hz₀ hlocal
  choose s hs hdata using hlocal
  let D : ∀ p, PoissonGreenConormalData e p.chart p.coordinate S ρ G
      (v p) (J p) (z₀ p) (s p) := fun p ↦ Classical.choice (hdata p)
  obtain ⟨N, P, hcover, hinside, hphysical⟩ :=
    exists_finite_physical_cover e g C hboundary v J z₀ s hz₀ D
  refine ⟨N, P, hcover, ?_⟩
  intro i
  let q := point e C (P i)
  refine ⟨s q, hs q, D q, ?_, ?_⟩
  · simpa only [q] using hinside i
  · simpa only [q] using hphysical i

/-- Pointwise propositional Green data can be selected simultaneously while
retaining the finite Rellich cover, its absorption estimates and the exact
local physical `L²` representatives. -/
theorem exists_finite_physical_rellich_cover_of_pointwise
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M)) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let _ : IsContMDiffRiemannianBundle (I e) 1 E
        (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ {S : Set M} {ρ : M → ℝ}
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
      (v : Point (M := M) e → CoordinatePlane → ℝ)
      (J : Point (M := M) e → Fin 2 → CoordinatePlane → ℝ)
      (z₀ : Point (M := M) e → CoordinatePlane)
      (_hz₀ : ∀ p, z₀ p =
        (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate)
      (_hlocal : ∀ p, ∃ s : ℝ, 0 < s ∧
        PoissonGreenConormalOn e p.chart p.coordinate S ρ G
          (v p) (J p) (z₀ p) s),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C) (err : Fin N → ℝ),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        (∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1) ∧
        (∀ i, 0 ≤ err i) ∧
        (∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
          ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
              e C (P i) y k l -
            RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
              e C (P i) k l‖ ≤ err i) ∧
        (∀ i,
          WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
            (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
              (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
                e C (P i)) * err i) ≤ 1 / 2) ∧
        ∀ i,
          let q := point e C (P i)
          ∃ (s : ℝ), 0 < s ∧
            ∃ D : PoissonGreenConormalData e q.chart q.coordinate S ρ G
                (v q) (J q) (z₀ q) s,
              (∀ y, y ∈ (P i).buffer →
                (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) y ∈ D.U) ∧
              ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
                  (coreBoundary e C (P i))),
                (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                    (coreBoundary e C (P i))]
                  reading e q.chart q.coordinate D.Q ∘
                    boundaryCoordinate e q.coordinate q.chart := by
  intro instMetric instContinuous instContDiff S ρ G v J z₀ hz₀ hlocal
  choose s hs hdata using hlocal
  let D : ∀ p, PoissonGreenConormalData e p.chart p.coordinate S ρ G
      (v p) (J p) (z₀ p) (s p) := fun p ↦ Classical.choice (hdata p)
  obtain ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, hinside, hphysical⟩ :=
    exists_finite_physical_rellich_cover e g C hboundary v J z₀ s hz₀ D
  refine ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, ?_⟩
  intro i
  let q := point e C (P i)
  exact ⟨s q, hs q, D q, (by simpa only [q] using hinside i),
    (by simpa only [q] using hphysical i)⟩

end SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_cover

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_cover_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_cover_of_pointwise

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_rellich_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_rellich_cover

/-- info: 'SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_rellich_cover_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_rellich_cover_of_pointwise
