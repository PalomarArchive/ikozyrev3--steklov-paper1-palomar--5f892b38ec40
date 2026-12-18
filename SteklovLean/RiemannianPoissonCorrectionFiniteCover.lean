module

public import SteklovLean.RiemannianPoissonCorrectionRegularity
public import SteklovLean.RiemannianFixedZeroTracePoissonFiniteCover
public import SteklovLean.FullChartBoundaryPartition
public import SteklovLean.FiniteL2Gluing
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# A finite physical conormal cover for the actual Poisson correction

This is the direct adapter from the pointwise boundary conclusion returned by
`RiemannianPoissonCorrectionRegularity.exists_regular_carrier` to the finite
physical cover.  It fixes the centered coordinate value and gradient readings
used by that theorem, then selects the retained Green packet at every boundary
point before compactness reduces the family to finitely many patches.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function Module
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonCorrectionFiniteCover

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet FullChartBoundaryParameter FullChartBoundaryTransition
open AffineHaarWeakTransport InvariantFieldChartLimits HalfSpaceW22Extension
open OriginalRobinFixedH2Regularity OriginalRobinRellichCover
open RiemannianFixedZeroTraceConormal RiemannianFixedZeroTracePoissonGreen
open RiemannianFixedZeroTracePoissonFiniteCover
open RiemannianGlobalBoundaryMeasure FullChartGlobalBoundaryMeasure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  halfSpaceBasis e

/-- The physical correction read in coordinates centered at a boundary
point.  This is definitionally the value family used by the regular-carrier
theorem. -/
def centeredValue (p : Point (M := M) e) (f : M → ℝ) : CoordinatePlane → ℝ :=
  fun x ↦ f ((extChartAt (I e) p.chart).symm
    ((affine (coordinateFrame e) (-coordinateFrame e p.coordinate)).symm x))

/-- The physical weak gradient read in the same centered chart. -/
def centeredFirst (p : Point (M := M) e)
    (G : ∀ q : M, TangentSpace (I e) q →L[ℝ] ℝ) :
    Fin 2 → CoordinatePlane → ℝ :=
  fun i x ↦ gradientFieldChartReading (I e) (b e) p.chart G i
    ((affine (coordinateFrame e) (-coordinateFrame e p.coordinate)).symm x)

/-- The image of the physical boundary point in its centered coordinates. -/
def centeredPoint (p : Point (M := M) e) : CoordinatePlane :=
  (affine (coordinateFrame e) (-coordinateFrame e p.coordinate)) p.coordinate

/-- One finite cover carrying all data required by the sourced reverse
Rellich estimate for the actual zero-Dirichlet Poisson correction.  The
patches, coefficient errors, Green packets and physical `L²` readings are
selected together. -/
structure FiniteSourcedRellichCover
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    (S : Set M) (ρ : M → ℝ)
    (G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ) (f : M → ℝ) where
  N : ℕ
  P : Fin N → Patch (I e) C
  err : Fin N → ℝ
  cover : ∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region
  cutoff_range : ∀ i x, (P i).cutoff x ∈ Icc (0 : ℝ) 1
  error_nonneg : ∀ i, 0 ≤ err i
  coefficient_close : ∀ i y, y ∈ (P i).buffer → ∀ k l : Fin 2,
    ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt
        e C (P i) y k l -
      RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
        e C (P i) k l‖ ≤ err i
  absorption : ∀ i,
    WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix
          e C (P i)) * err i) ≤ 1 / 2
  radius : Fin N → ℝ
  radius_pos : ∀ i, 0 < radius i
  data : ∀ i,
    let q := point e C (P i)
    PoissonGreenConormalData e q.chart q.coordinate S ρ G
      (centeredValue e q f) (centeredFirst e q G) (centeredPoint e q) (radius i)
  buffer_inside : ∀ i y, y ∈ (P i).buffer →
    let q := point e C (P i)
    (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) y ∈
      (data i).U
  readingPiece : ∀ i, Lp ℝ 2
    ((boundaryMeasure e C g hboundary).restrict (coreBoundary e C (P i)))
  readingPiece_ae : ∀ i,
    let q := point e C (P i)
    (readingPiece i : M → ℝ) =ᵐ[
        (boundaryMeasure e C g hboundary).restrict (coreBoundary e C (P i))]
      reading e q.chart q.coordinate (data i).Q ∘
        boundaryCoordinate e q.coordinate q.chart

/-- The pointwise boundary package produced for the actual regular Poisson
correction yields finitely many physical `L²(ds_g)` conormal pieces. -/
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
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} (f : M → ℝ)
      (_hlocal : ∀ (chart : M) (z : E), z ∈ frontier (range (I e)) →
        z ∈ (extChartAt (I e) chart).target →
        ∃ radius : ℝ, 0 < radius ∧
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          OriginalCenteredFixedHessian.OnBall
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          FirstTraceOn
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun _ ↦ 0) (T z) radius ∧
          GreenConormalOn e chart z
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          PoissonGreenConormalOn e chart z S ρ G
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        ∀ i,
          let q := point e C (P i)
          ∃ (s : ℝ), 0 < s ∧
            ∃ D : PoissonGreenConormalData e q.chart q.coordinate S ρ G
                (centeredValue e q f) (centeredFirst e q G) (centeredPoint e q) s,
              (∀ y, y ∈ (P i).buffer →
                (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) y ∈ D.U) ∧
              ∃ w : Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
                  (coreBoundary e C (P i))),
                (w : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                    (coreBoundary e C (P i))]
                  reading e q.chart q.coordinate D.Q ∘
                    boundaryCoordinate e q.coordinate q.chart := by
  intro instMetric instContinuous instContDiff S ρ G f hlocal
  apply exists_finite_physical_cover_of_pointwise e g C hboundary
    (fun p ↦ centeredValue e p f) (fun p ↦ centeredFirst e p G)
    (fun p ↦ centeredPoint e p)
  · intro p
    rfl
  · intro p
    obtain ⟨s, hs, _hH2, _htrace, _hgreen, hpoisson⟩ :=
      hlocal p.chart p.coordinate p.in_frontier p.in_target
    exact ⟨s, hs, hpoisson⟩

/-- The pointwise regularity package for the actual correction constructs a
single `FiniteSourcedRellichCover`.  No local datum or Rellich patch is
reselected after this theorem. -/
theorem exists_finite_sourced_rellich_cover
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
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} (f : M → ℝ)
      (_hlocal : ∀ (chart : M) (z : E), z ∈ frontier (range (I e)) →
        z ∈ (extChartAt (I e) chart).target →
        ∃ radius : ℝ, 0 < radius ∧
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          OriginalCenteredFixedHessian.OnBall
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          FirstTraceOn
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun _ ↦ 0) (T z) radius ∧
          GreenConormalOn e chart z
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          PoissonGreenConormalOn e chart z S ρ G
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius),
      Nonempty (FiniteSourcedRellichCover e g C hboundary S ρ G f) := by
  intro instMetric instContinuous instContDiff S ρ G f hlocal
  have hpoint (p : Point (M := M) e) : ∃ s : ℝ, 0 < s ∧
      PoissonGreenConormalOn e p.chart p.coordinate S ρ G
        (centeredValue e p f) (centeredFirst e p G) (centeredPoint e p) s := by
    obtain ⟨s, hs, _hH2, _htrace, _hgreen, hpoisson⟩ :=
      hlocal p.chart p.coordinate p.in_frontier p.in_target
    exact ⟨s, hs, hpoisson⟩
  obtain ⟨N, P, err, hcover, hcut, herr, hclose, hsmall, hpieces⟩ :=
    RiemannianFixedZeroTracePoissonFiniteCover.exists_finite_physical_rellich_cover_of_pointwise
      e g C hboundary (fun p ↦ centeredValue e p f)
        (fun p ↦ centeredFirst e p G) (fun p ↦ centeredPoint e p)
        (fun _ ↦ rfl) hpoint
  dsimp only at hpieces
  choose radius hradius data hinside readingPiece hreading using hpieces
  exact ⟨{
    N := N
    P := P
    err := err
    cover := hcover
    cutoff_range := hcut
    error_nonneg := herr
    coefficient_close := hclose
    absorption := hsmall
    radius := radius
    radius_pos := hradius
    data := data
    buffer_inside := hinside
    readingPiece := readingPiece
    readingPiece_ae := hreading
  }⟩

set_option maxHeartbeats 1200000

/-- A prescribed sourced Rellich cover admits a partition-weighted global
`L²(ds_g)` representative.  Unlike `exists_partition_weighted_conormal`
below, this theorem does not reselect the finite cover: the local pieces in
the representative are exactly `F.readingPiece`, so estimates proved from
the Rellich data stored in `F` apply to the same global candidate. -/
theorem FiniteSourcedRellichCover.exists_partition_weighted_candidate
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} {f : M → ℝ}
    (F : FiniteSourcedRellichCover e g C hboundary S ρ G f) :
    ∃ (Q : FullChartBoundaryPartition.Partition (I e) C F.P)
        (n : Lp ℝ 2 (boundaryMeasure e C g hboundary)),
      ((n : M → ℝ) =ᵐ[boundaryMeasure e C g hboundary]
        fun p ↦ ∑ i,
          (coreBoundary e C (F.P i)).indicator
            (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p) ∧
      ∀ (φ : M → ℝ), MemLp φ 2 (boundaryMeasure e C g hboundary) →
        Integrable (fun p ↦ (n : M → ℝ) p * φ p)
          (boundaryMeasure e C g hboundary) ∧
        (∫ p, (n : M → ℝ) p * φ p ∂boundaryMeasure e C g hboundary) =
          ∑ i, ∫ p in coreBoundary e C (F.P i),
            (Q.weights i p *
              (reading e (point e C (F.P i)).chart
                (point e C (F.P i)).coordinate (F.data i).Q ∘
                  boundaryCoordinate e (point e C (F.P i)).coordinate
                    (point e C (F.P i)).chart) p) * φ p
              ∂boundaryMeasure e C g hboundary := by
  let Q : FullChartBoundaryPartition.Partition (I e) C F.P :=
    Classical.choice
      (FullChartBoundaryPartition.exists_partition (I e) C F.P F.cover)
  let ν := boundaryMeasure e C g hboundary
  let U : Fin F.N → Set M := fun i ↦ coreBoundary e C (F.P i)
  have hU (i : Fin F.N) : MeasurableSet (U i) :=
    (isCompact_coreBoundary e C (F.P i)).measurableSet
  have hweight (i : Fin F.N) : MemLp (Q.weights i) ∞ (ν.restrict (U i)) := by
    apply memLp_top_of_bound
      ((Q.weights i).contMDiff.continuous.aestronglyMeasurable.restrict) 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (Q.bounds i p).1]
    exact (Q.bounds i p).2
  have hweighted (i : Fin F.N) : MemLp
      (fun p ↦ Q.weights i p * (F.readingPiece i : M → ℝ) p) 2
        (ν.restrict (U i)) :=
    by simpa only [mul_comm] using (hweight i).mul' (Lp.memLp (F.readingPiece i))
  let weighted (i : Fin F.N) : Lp ℝ 2 (ν.restrict (U i)) :=
    (hweighted i).toLp
      (fun p ↦ Q.weights i p * (F.readingPiece i : M → ℝ) p)
  have hweighted_read (i : Fin F.N) :
      (weighted i : M → ℝ) =ᵐ[ν.restrict (U i)]
        fun p ↦ Q.weights i p * (F.readingPiece i : M → ℝ) p :=
    (hweighted i).coeFn_toLp
  let returned (i : Fin F.N) : Lp ℝ 2 ν :=
    FiniteL2Gluing.extend ν (hU i) (Subset.refl (U i)) (weighted i)
  have hreturned (i : Fin F.N) :
      (returned i : M → ℝ) =ᵐ[ν]
        (U i).indicator
          (fun p ↦ Q.weights i p * (F.readingPiece i : M → ℝ) p) := by
    filter_upwards [FiniteL2Gluing.extend_coe_ae ν (hU i) (Subset.refl (U i))
      (weighted i), ae_imp_of_ae_restrict (hweighted_read i)] with p hp hread
    rw [hp]
    by_cases hpU : p ∈ U i
    · simp only [indicator_of_mem hpU, hread hpU]
    · simp only [indicator_of_notMem hpU]
  let n : Lp ℝ 2 ν := ∑ i, returned i
  have hall : ∀ᵐ p ∂ν, ∀ i, (returned i : M → ℝ) p =
      (U i).indicator
        (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p :=
    ae_all_iff.mpr hreturned
  have hnread : (n : M → ℝ) =ᵐ[ν] fun p ↦ ∑ i,
      (coreBoundary e C (F.P i)).indicator
        (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ returned, hall] with p hp hallp
    change ((∑ i, returned i : Lp ℝ 2 ν) : M → ℝ) p = _
    rw [hp]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ by simpa only [U] using hallp i)
  refine ⟨Q, n, hnread, ?_⟩
  intro φ hφ
  have hpair (i : Fin F.N) : Integrable
      (fun p ↦ (returned i : M → ℝ) p * φ p) ν :=
    (Lp.memLp (returned i)).integrable_mul hφ
  have hlocalPair (i : Fin F.N) :
      (∫ p, (returned i : M → ℝ) p * φ p ∂ν) =
        ∫ p in U i,
          (Q.weights i p * (F.readingPiece i : M → ℝ) p) * φ p ∂ν := by
    have heq : (fun p ↦ (returned i : M → ℝ) p * φ p) =ᵐ[ν]
        (U i).indicator (fun p ↦
          (Q.weights i p * (F.readingPiece i : M → ℝ) p) * φ p) := by
      filter_upwards [hreturned i] with p hp
      by_cases hpU : p ∈ U i
      · simp only [hp, indicator_of_mem hpU]
      · simp only [hp, indicator_of_notMem hpU, zero_mul]
    exact (integral_congr_ae heq).trans (integral_indicator (hU i))
  have hlocalPairReading (i : Fin F.N) :
      (∫ p in U i,
          (Q.weights i p * (F.readingPiece i : M → ℝ) p) * φ p ∂ν) =
        ∫ p in U i,
          (Q.weights i p *
            (reading e (point e C (F.P i)).chart
              (point e C (F.P i)).coordinate (F.data i).Q ∘
                boundaryCoordinate e (point e C (F.P i)).coordinate
                  (point e C (F.P i)).chart) p) * φ p ∂ν := by
    apply integral_congr_ae
    filter_upwards [F.readingPiece_ae i] with p hp
    rw [hp]
  have hnSum : (fun p ↦ (n : M → ℝ) p * φ p) =ᵐ[ν]
      fun p ↦ ∑ i, (returned i : M → ℝ) p * φ p := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ returned] with p hp
    change ((∑ i, returned i : Lp ℝ 2 ν) : M → ℝ) p * φ p = _
    rw [hp, Finset.sum_apply, Finset.sum_mul]
  refine ⟨(Lp.memLp n).integrable_mul hφ, ?_⟩
  calc
    (∫ p, (n : M → ℝ) p * φ p ∂ν) =
        ∫ p, ∑ i, (returned i : M → ℝ) p * φ p ∂ν :=
      integral_congr_ae hnSum
    _ = ∑ i, ∫ p, (returned i : M → ℝ) p * φ p ∂ν :=
      integral_finsetSum Finset.univ (fun i _ ↦ hpair i)
    _ = ∑ i, ∫ p in coreBoundary e C (F.P i),
          (Q.weights i p *
            (reading e (point e C (F.P i)).chart
              (point e C (F.P i)).coordinate (F.data i).Q ∘
                boundaryCoordinate e (point e C (F.P i)).coordinate
                  (point e C (F.P i)).chart) p) * φ p ∂ν := by
      exact Finset.sum_congr rfl (fun i _ ↦ by
        simpa only [U] using (hlocalPair i).trans (hlocalPairReading i))

/-- The square mass of a partition-weighted candidate on a prescribed
sourced Rellich cover is bounded by the finite sum of the square masses of
the cover's local conormal pieces.  The harmless factor `F.N` records the
elementary finite-sum Cauchy--Schwarz estimate. -/
theorem FiniteSourcedRellichCover.integral_sq_candidate_le
    (g : ContMDiffRiemannianMetric (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p))
    [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
    [IsContinuousRiemannianBundle E
      (fun p : M ↦ TangentSpace (I e) p)]
    [IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p)]
    (C : CountableChartCover (M := M) (I e))
    (hboundary : IsCompact ((I e).boundary M))
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} {f : M → ℝ}
    (F : FiniteSourcedRellichCover e g C hboundary S ρ G f)
    (Q : FullChartBoundaryPartition.Partition (I e) C F.P)
    (n : Lp ℝ 2 (boundaryMeasure e C g hboundary))
    (hn : (n : M → ℝ) =ᵐ[boundaryMeasure e C g hboundary]
      fun p ↦ ∑ i,
        (coreBoundary e C (F.P i)).indicator
          (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p) :
    (∫ p, (n : M → ℝ) p ^ 2 ∂boundaryMeasure e C g hboundary) ≤
      (F.N : ℝ) * ∑ i, ∫ p in coreBoundary e C (F.P i),
        (F.readingPiece i : M → ℝ) p ^ 2
          ∂boundaryMeasure e C g hboundary := by
  let ν := boundaryMeasure e C g hboundary
  let U : Fin F.N → Set M := fun i ↦ coreBoundary e C (F.P i)
  have hU (i : Fin F.N) : MeasurableSet (U i) :=
    (isCompact_coreBoundary e C (F.P i)).measurableSet
  have hpiece (i : Fin F.N) : Integrable
      ((U i).indicator (fun p ↦ (F.readingPiece i : M → ℝ) p ^ 2)) ν := by
    apply IntegrableOn.integrable_indicator _ (hU i)
    exact (Lp.memLp (F.readingPiece i)).integrable_sq
  have hsum : Integrable
      (fun p ↦ ∑ i, (U i).indicator
        (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p) ν :=
    integrable_finsetSum Finset.univ (fun i _ ↦ hpiece i)
  have hright : Integrable
      (fun p ↦ (F.N : ℝ) * ∑ i, (U i).indicator
        (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p) ν :=
    hsum.const_mul F.N
  have hpoint (p : M) :
      (∑ i, (U i).indicator
        (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p) ^ 2 ≤
        (F.N : ℝ) * ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p := by
    calc
      (∑ i, (U i).indicator
          (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p) ^ 2 ≤
          (Finset.univ.card : ℝ) * ∑ i,
            ((U i).indicator
              (fun x ↦ Q.weights i x * (F.readingPiece i : M → ℝ) x) p) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ (F.N : ℝ) * ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p := by
        rw [Finset.card_fin]
        gcongr with i
        by_cases hpU : p ∈ U i
        · simp only [indicator_of_mem hpU]
          rw [mul_pow]
          apply mul_le_of_le_one_left (sq_nonneg _)
          nlinarith [(Q.bounds i p).1, (Q.bounds i p).2]
        · simp only [indicator_of_notMem hpU,
            zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
          exact le_rfl
  have hmono :
      (∫ p, (n : M → ℝ) p ^ 2 ∂ν) ≤
        ∫ p, (F.N : ℝ) * ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p ∂ν := by
    apply integral_mono_ae (Lp.memLp n).integrable_sq hright
    filter_upwards [hn] with p hp
    rw [hp]
    exact hpoint p
  calc
    (∫ p, (n : M → ℝ) p ^ 2 ∂ν) ≤
        ∫ p, (F.N : ℝ) * ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p ∂ν := hmono
    _ = (F.N : ℝ) * ∫ p, ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p ∂ν :=
      integral_const_mul (μ := ν) (F.N : ℝ)
        (fun p ↦ ∑ i, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p)
    _ = (F.N : ℝ) * ∑ i, ∫ p, (U i).indicator
          (fun x ↦ (F.readingPiece i : M → ℝ) x ^ 2) p ∂ν := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ hpiece i)]
    _ = (F.N : ℝ) * ∑ i, ∫ p in coreBoundary e C (F.P i),
          (F.readingPiece i : M → ℝ) p ^ 2 ∂ν := by
      congr 1
      exact Finset.sum_congr rfl (fun i _ ↦ by
        simpa only [U] using integral_indicator (hU i)
          (μ := ν) (f := fun p ↦ (F.readingPiece i : M → ℝ) p ^ 2))

/-- The finite correction cover admits a smooth physical partition and a
single global `L²(ds_g)` candidate obtained by the partition-weighted sum of
the selected local Green conormals.  Its displayed representative is exact;
the subsequent global Green theorem must identify this candidate with the
distributional conormal. -/
theorem exists_partition_weighted_conormal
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
      {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ} (f : M → ℝ)
      (_hlocal : ∀ (chart : M) (z : E), z ∈ frontier (range (I e)) →
        z ∈ (extChartAt (I e) chart).target →
        ∃ radius : ℝ, 0 < radius ∧
          let T := affine (coordinateFrame e) (-coordinateFrame e z)
          OriginalCenteredFixedHessian.OnBall
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          FirstTraceOn
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun _ ↦ 0) (T z) radius ∧
          GreenConormalOn e chart z
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius ∧
          PoissonGreenConormalOn e chart z S ρ G
            (fun x ↦ f ((extChartAt (I e) chart).symm (T.symm x)))
            (fun i x ↦ gradientFieldChartReading
              (I e) (b e) chart G i (T.symm x))
            (T z) radius),
      ∃ (N : ℕ) (P : Fin N → Patch (I e) C)
          (Q : FullChartBoundaryPartition.Partition (I e) C P),
        (∀ p ∈ (I e).boundary M, ∃ i, p ∈ (P i).region) ∧
        ∃ (s : Fin N → ℝ)
          (D : ∀ i,
            let q := point e C (P i)
            PoissonGreenConormalData e q.chart q.coordinate S ρ G
              (centeredValue e q f) (centeredFirst e q G) (centeredPoint e q) (s i))
          (w : ∀ i, Lp ℝ 2 ((boundaryMeasure e C g hboundary).restrict
            (coreBoundary e C (P i)))),
          (∀ i, 0 < s i) ∧
          (∀ i y, y ∈ (P i).buffer →
            let q := point e C (P i)
            (affine (coordinateFrame e) (-coordinateFrame e q.coordinate)) y ∈ (D i).U) ∧
          (∀ i,
            let q := point e C (P i)
            (w i : M → ℝ) =ᵐ[(boundaryMeasure e C g hboundary).restrict
                (coreBoundary e C (P i))]
              reading e q.chart q.coordinate (D i).Q ∘
                boundaryCoordinate e q.coordinate q.chart) ∧
          ∃ n : Lp ℝ 2 (boundaryMeasure e C g hboundary),
            ((n : M → ℝ) =ᵐ[boundaryMeasure e C g hboundary]
              fun p ↦ ∑ i,
                (coreBoundary e C (P i)).indicator
                  (fun x ↦ Q.weights i x *
                    (reading e (point e C (P i)).chart
                      (point e C (P i)).coordinate (D i).Q ∘
                        boundaryCoordinate e (point e C (P i)).coordinate
                          (point e C (P i)).chart) x) p) ∧
            ∀ (φ : M → ℝ), MemLp φ 2 (boundaryMeasure e C g hboundary) →
              Integrable (fun p ↦ (n : M → ℝ) p * φ p)
                (boundaryMeasure e C g hboundary) ∧
              (∫ p, (n : M → ℝ) p * φ p ∂boundaryMeasure e C g hboundary) =
                ∑ i, ∫ p in coreBoundary e C (P i),
                  (Q.weights i p *
                    (reading e (point e C (P i)).chart
                      (point e C (P i)).coordinate (D i).Q ∘
                        boundaryCoordinate e (point e C (P i)).coordinate
                          (point e C (P i)).chart) p) * φ p
                    ∂boundaryMeasure e C g hboundary := by
  intro instMetric instContinuous instContDiff S ρ G f hlocal
  obtain ⟨N, P, hcover, hpieces⟩ :=
    exists_finite_physical_cover e g C hboundary f hlocal
  let Q : FullChartBoundaryPartition.Partition (I e) C P :=
    Classical.choice (FullChartBoundaryPartition.exists_partition (I e) C P hcover)
  dsimp only at hpieces
  choose s hs D hinside w hw using hpieces
  let ν := boundaryMeasure e C g hboundary
  let U : Fin N → Set M := fun i ↦ coreBoundary e C (P i)
  have hU (i : Fin N) : MeasurableSet (U i) :=
    (isCompact_coreBoundary e C (P i)).measurableSet
  have hweight (i : Fin N) : MemLp (Q.weights i) ∞ (ν.restrict (U i)) := by
    apply memLp_top_of_bound
      ((Q.weights i).contMDiff.continuous.aestronglyMeasurable.restrict) 1
    filter_upwards [] with p
    rw [Real.norm_eq_abs, abs_of_nonneg (Q.bounds i p).1]
    exact (Q.bounds i p).2
  have hweighted (i : Fin N) : MemLp
      (fun p ↦ Q.weights i p * (w i : M → ℝ) p) 2 (ν.restrict (U i)) :=
    by simpa only [mul_comm] using (hweight i).mul' (Lp.memLp (w i))
  let weighted (i : Fin N) : Lp ℝ 2 (ν.restrict (U i)) :=
    (hweighted i).toLp (fun p ↦ Q.weights i p * (w i : M → ℝ) p)
  have hweighted_read (i : Fin N) :
      (weighted i : M → ℝ) =ᵐ[ν.restrict (U i)] fun p ↦ Q.weights i p *
        (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
          boundaryCoordinate e (point e C (P i)).coordinate
            (point e C (P i)).chart) p := by
    filter_upwards [(hweighted i).coeFn_toLp, hw i] with p hp hread
    rw [hp, hread]
  let returned (i : Fin N) : Lp ℝ 2 ν :=
    FiniteL2Gluing.extend ν (hU i) (Subset.refl (U i)) (weighted i)
  have hreturned (i : Fin N) :
      (returned i : M → ℝ) =ᵐ[ν]
        (U i).indicator (fun p ↦ Q.weights i p *
          (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
            boundaryCoordinate e (point e C (P i)).coordinate
              (point e C (P i)).chart) p) := by
    filter_upwards [FiniteL2Gluing.extend_coe_ae ν (hU i) (Subset.refl (U i))
      (weighted i), ae_imp_of_ae_restrict (hweighted_read i)] with p hp hread
    rw [hp]
    by_cases hpU : p ∈ U i
    · simp only [indicator_of_mem hpU, hread hpU]
    · simp only [indicator_of_notMem hpU]
  let n : Lp ℝ 2 ν := ∑ i, returned i
  have hall : ∀ᵐ p ∂ν, ∀ i, (returned i : M → ℝ) p =
      (U i).indicator (fun x ↦ Q.weights i x *
        (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
          boundaryCoordinate e (point e C (P i)).coordinate
            (point e C (P i)).chart) x) p :=
    ae_all_iff.mpr hreturned
  have hnread : (n : M → ℝ) =ᵐ[ν] fun p ↦ ∑ i,
      (coreBoundary e C (P i)).indicator
        (fun x ↦ Q.weights i x *
          (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
            boundaryCoordinate e (point e C (P i)).coordinate
              (point e C (P i)).chart) x) p := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ returned, hall] with p hp hallp
    change ((∑ i, returned i : Lp ℝ 2 ν) : M → ℝ) p = _
    rw [hp]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ by simpa only [U] using hallp i)
  refine ⟨N, P, Q, hcover, s, D, w, hs, hinside, hw, n, hnread, ?_⟩
  intro φ hφ
  have hpair (i : Fin N) : Integrable
      (fun p ↦ (returned i : M → ℝ) p * φ p) ν :=
    (Lp.memLp (returned i)).integrable_mul hφ
  have hlocalPair (i : Fin N) :
      (∫ p, (returned i : M → ℝ) p * φ p ∂ν) =
        ∫ p in U i, (Q.weights i p *
          (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
            boundaryCoordinate e (point e C (P i)).coordinate
              (point e C (P i)).chart) p) * φ p ∂ν := by
    have heq : (fun p ↦ (returned i : M → ℝ) p * φ p) =ᵐ[ν]
        (U i).indicator (fun p ↦ (Q.weights i p *
          (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
            boundaryCoordinate e (point e C (P i)).coordinate
              (point e C (P i)).chart) p) * φ p) := by
      filter_upwards [hreturned i] with p hp
      by_cases hpU : p ∈ U i
      · simp only [hp, indicator_of_mem hpU]
      · simp only [hp, indicator_of_notMem hpU, zero_mul]
    exact (integral_congr_ae heq).trans (integral_indicator (hU i))
  have hnSum : (fun p ↦ (n : M → ℝ) p * φ p) =ᵐ[ν]
      fun p ↦ ∑ i, (returned i : M → ℝ) p * φ p := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ returned] with p hp
    change ((∑ i, returned i : Lp ℝ 2 ν) : M → ℝ) p * φ p = _
    rw [hp, Finset.sum_apply, Finset.sum_mul]
  refine ⟨(Lp.memLp n).integrable_mul hφ, ?_⟩
  calc
    (∫ p, (n : M → ℝ) p * φ p ∂ν) =
        ∫ p, ∑ i, (returned i : M → ℝ) p * φ p ∂ν := integral_congr_ae hnSum
    _ = ∑ i, ∫ p, (returned i : M → ℝ) p * φ p ∂ν :=
      integral_finsetSum Finset.univ (fun i _ ↦ hpair i)
    _ = ∑ i, ∫ p in coreBoundary e C (P i),
          (Q.weights i p *
            (reading e (point e C (P i)).chart (point e C (P i)).coordinate (D i).Q ∘
              boundaryCoordinate e (point e C (P i)).coordinate
                (point e C (P i)).chart) p) * φ p ∂ν := by
      exact Finset.sum_congr rfl (fun i _ ↦ by simpa only [U] using hlocalPair i)

end SteklovLean.RiemannianPoissonCorrectionFiniteCover

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_finite_sourced_rellich_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_finite_sourced_rellich_cover

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_finite_physical_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_finite_physical_cover

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover.exists_partition_weighted_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover.exists_partition_weighted_candidate

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover.integral_sq_candidate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.FiniteSourcedRellichCover.integral_sq_candidate_le

/-- info: 'SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_partition_weighted_conormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonCorrectionFiniteCover.exists_partition_weighted_conormal
