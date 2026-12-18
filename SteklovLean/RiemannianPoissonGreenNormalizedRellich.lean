module

public import SteklovLean.RiemannianPoissonGreenSourcedRellich
public import SteklovLean.RiemannianRellichSourceNorm
public import SteklovLean.RiemannianNormalizedRobinConormal

@[expose] public section

/-!
# Normalized sourced Rellich packets for a retained Poisson solution

The physical coefficient stored by `PoissonGreenConormalData` agrees with
the frozen-extension coefficient used by the intrinsic Rellich estimate on
the common unit plateau.  This module chooses the final compact cutoff in
that plateau and transports the sourced divergence bound through the exact
boundary normalizer.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonGreenNormalizedRellich

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits RiemannianChartFlux RiemannianChartArea
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
open RiemannianFixedZeroTracePoissonGreen
open RiemannianBoundaryRellichCoefficient RiemannianRellichSourceNorm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]

abbrev I (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
  ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
abbrev b (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) := halfSpaceBasis e
local notation "ν" => volume.restrict upperHalfPlane

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E
    (fun p : M ↦ TangentSpace (I e) p)]

/-- The exact output needed after transporting a sourced compact Poisson
packet into the normalized coordinates of one Rellich patch. -/
def NormalizedSourceEstimateAt
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s) (η : CoordinatePlane → ℝ) (C₀ : ℝ) : Prop :=
  let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
  let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
    (coordinateAxis i) (coordinateAxis j)
  let K := tsupport D.a ∩ upperHalfPlane
  let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
    ((extChartAt (I e) (C.centres P.chartIndex)).symm
      ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
    (S.indicator ρ)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
  let R := K.indicator (fun x ↦ D.a x * rawSource x)
  ∃ Qη : UpperGreenW22Data
      (mulValue η (fun x ↦ D.χ x * v x))
      (mulFirst η (fun x ↦ D.χ x * v x) q)
      (mulSecond η (fun x ↦ D.χ x * v x) q r),
    Qη.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) ∧
    Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) ∧
    (∀ i t, Qη.firstTrace i t =
      η (boundaryPoint t) * D.Q.firstTrace i t +
        fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
          D.Q.valueTrace t) ∧
    tsupport (mulValue η (fun x ↦ D.χ x * v x)) ⊆ tsupport η ∧
    (∀ i, tsupport (mulFirst η (fun x ↦ D.χ x * v x) q i) ⊆ tsupport η) ∧
    (∀ i j, tsupport (mulSecond η (fun x ↦ D.χ x * v x) q r i j) ⊆
      tsupport η) ∧
    MemLp (RiemannianRellichSourceNorm.source e C P
      (mulFirst η (fun x ↦ D.χ x * v x) q)
      (mulSecond η (fun x ↦ D.χ x * v x) q r)) 2 ν ∧
    (∫ x, (RiemannianRellichSourceNorm.source e C P
      (mulFirst η (fun x ↦ D.χ x * v x) q)
      (mulSecond η (fun x ↦ D.χ x * v x) q r) x)^2 ∂ν) ≤
      RiemannianRellichSourceNorm.factor e C P *
        (2 * ((∫ x, (R x)^2 ∂ν) +
          C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2 ∂ν) +
            ∑ i, ∫ x in tsupport η, (q i x)^2 ∂ν)))

/-- Existential form used by the general Rellich API.  The stronger
`NormalizedSourceEstimateAt` records a prescribed geometry-first constant. -/
def NormalizedSourceEstimate
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s) (η : CoordinatePlane → ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ NormalizedSourceEstimateAt e C P D η C₀

/-- A prescribed smooth compact cutoff supported in the physical Poisson
plateau and in the unit plateau of a Rellich patch gives a normalized source
bound for the exact compact Green packet.  The output retains the zero value
and tangential traces needed by the reverse Rellich inequality. -/
theorem PoissonGreenConormalData.normalized_source_of_cutoff_with_constant
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ D.U)
    (hηpatch : ∀ x ∈ tsupport η,
      P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    (C₀ : ℝ)
    (hbound : HalfSpaceFluxCutoffSourcedBound.UniformBound
      (RiemannianRellichSourceNorm.outerCoefficient e C P D.a) η C₀) :
    NormalizedSourceEstimateAt e C P D η C₀ := by
  have hsource := D.source_memLp
  dsimp only at hsource
  unfold NormalizedSourceEstimateAt
  dsimp only
  have hAeq : RiemannianRellichSourceNorm.outerCoefficient e C P D.a =
      fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
        (C.centres P.chartIndex) i j
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) := by
    rfl
  have hformula : ∀ᵐ x ∂ν, x ∈ D.U →
      divergence (RiemannianRellichSourceNorm.outerCoefficient e C P D.a)
        (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
        (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
          (coordinateAxis i) (coordinateAxis j)) x =
      -((tsupport D.a ∩ upperHalfPlane).indicator (fun x ↦ D.a x *
        (area (I e) (b e) (C.centres P.chartIndex)
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
        (S.indicator ρ)
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)))) x) := by
    rw [hAeq]
    exact D.formula.1
  obtain ⟨hphysicalMem, hphysicalBound⟩ := hbound
    (fun x ↦ D.χ x * v x)
    (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
    (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
      (coordinateAxis i) (coordinateAxis j))
    ((tsupport D.a ∩ upperHalfPlane).indicator (fun x ↦ D.a x *
      (area (I e) (b e) (C.centres P.chartIndex)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
      (S.indicator ρ)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)))))
    D.Q.value_memLp D.Q.first_memLp hsource D.U hηU hformula
  have hχ (x : CoordinatePlane) (hx : x ∈ tsupport η) : D.a x = 1 :=
    D.a_one x (hηU hx)
  obtain ⟨hnormalizedMem, hnormalizedBound⟩ :=
    RiemannianRellichSourceNorm.cutoff_source_bound e C P D.a η hη hχ
      hηpatch (fun x ↦ D.χ x * v x)
      (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
      (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
        (coordinateAxis i) (coordinateAxis j))
      hphysicalMem hphysicalBound
  obtain ⟨hvalueSupport, hfirstSupport, hsecondSupport⟩ :=
    HalfSpaceGreenCompactCutoff.support η (fun x ↦ D.χ x * v x)
      (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
      (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
        (coordinateAxis i) (coordinateAxis j))
  let Qη := HalfSpaceGreenCompactCutoff.of_compact D.Q η hη hηc
  have hvalueZero : Qη.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [D.value_zero] with t ht
    rw [HalfSpaceGreenCompactCutoff.value_trace]
    by_cases htO : boundaryPoint t ∈ D.O
    · rw [ht htO, mul_zero]
      rfl
    · have htSupport : boundaryPoint t ∉ tsupport η := fun hmem ↦
        htO (D.U_subset (hηU hmem))
      rw [image_eq_zero_of_notMem_tsupport htSupport, zero_mul]
      rfl
  have htangentZero : Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
      Qη hvalueZero
  have hfirstTrace (i : Fin 2) (t : ℝ) : Qη.firstTrace i t =
      η (boundaryPoint t) * D.Q.firstTrace i t +
        fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
          D.Q.valueTrace t :=
    HalfSpaceGreenCompactCutoff.first_trace D.Q η hη hηc i t
  exact ⟨Qη, hvalueZero, htangentZero, hfirstTrace, hvalueSupport,
    hfirstSupport, hsecondSupport, hnormalizedMem, hnormalizedBound⟩

/-- A prescribed smooth compact cutoff supported in the physical Poisson
plateau and in the unit plateau of a Rellich patch gives an existential
normalized source estimate. -/
theorem PoissonGreenConormalData.normalized_source_of_cutoff
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ D.U)
    (hηpatch : ∀ x ∈ tsupport η,
      P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    (hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) :
    NormalizedSourceEstimate e C P D η := by
  have hAeq : RiemannianRellichSourceNorm.outerCoefficient e C P D.a =
      fun i j x ↦ D.a x * fluxCoeff (I e) (b e)
        (C.centres P.chartIndex) i j
          ((extChartAt (I e) (C.centres P.chartIndex)).symm
            ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) := by
    rfl
  obtain ⟨C₀, hC₀, hbound⟩ :=
    HalfSpaceFluxCutoffSourcedBound.exists_uniformBound
      (RiemannianRellichSourceNorm.outerCoefficient e C P D.a)
      (by
        intro i j
        rw [hAeq]
        exact D.coefficient_regular i j)
      η hη hηc (fun x ↦ (hηrange x).2.2)
  exact ⟨C₀, hC₀,
    SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff_with_constant
      e C P D η hη hηc hηU hηpatch C₀ hbound⟩

/-- The exact product trace formula identifies every boundary row of the
localized packet with the cutoff times the corresponding row of the retained
physical packet.  The derivative-of-cutoff correction vanishes from the zero
Dirichlet trace, including outside the physical plateau by support locality. -/
theorem PoissonGreenConormalData.localized_conormal_row
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
    {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
    {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Qη : UpperGreenW22Data fη Jη Hη)
    (hfirstTrace : ∀ i t, Qη.firstTrace i t =
      η (boundaryPoint t) * D.Q.firstTrace i t +
        fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
          D.Q.valueTrace t)
    (β : Fin 2 → ℝ → ℝ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, β j t * Qη.firstTrace j t) =
        η (boundaryPoint t) * (-(∑ j, β j t * D.Q.firstTrace j t)) := by
  filter_upwards [D.value_zero] with t ht
  by_cases htO : boundaryPoint t ∈ D.O
  · simp_rw [hfirstTrace]
    rw [ht htO]
    simp only [mul_zero, add_zero, Fin.sum_univ_two]
    ring
  · have htSupport : boundaryPoint t ∉ tsupport η := fun hmem ↦
      htO (D.U_subset (hηU hmem))
    have hηzero : η (boundaryPoint t) = 0 :=
      image_eq_zero_of_notMem_tsupport htSupport
    have hderivZero (j : Fin 2) :
        fderiv ℝ η (boundaryPoint t) (coordinateAxis j) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun x ↦ fderiv ℝ η x (coordinateAxis j))
        (fun hmem ↦ htSupport
          ((tsupport_fderiv_apply_subset ℝ (coordinateAxis j)) hmem))
    simp_rw [hfirstTrace]
    simp [hηzero, hderivZero]

/-- The normalized conormal of the compact packet is exactly the normalized
physical row of the original retained Poisson packet, multiplied by the same
cutoff.  This is the bridge from the reverse Rellich trace estimate back to
the physical boundary datum. -/
theorem PoissonGreenConormalData.normalized_conormal_eq_physicalRow
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hηU : tsupport η ⊆ D.U)
    (hηpatch : ∀ x ∈ tsupport η,
      P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1)
    {fη : CoordinatePlane → ℝ} {Jη : Fin 2 → CoordinatePlane → ℝ}
    {Hη : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (Qη : UpperGreenW22Data fη Jη Hη)
    (hJη : ∀ i, tsupport (Jη i) ⊆ tsupport η)
    (hHη : ∀ i j, tsupport (Hη i j) ⊆ tsupport η)
    (hfirstTrace : ∀ i t, Qη.firstTrace i t =
      η (boundaryPoint t) * D.Q.firstTrace i t +
        fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
          D.Q.valueTrace t) :
    let R := fun t ↦ -(∑ j,
      RiemannianNormalizedRobinConormal.physicalRow e C P j t *
        D.Q.firstTrace j t)
    ∀ᵐ t ∂(volume : Measure ℝ),
      RiemannianRellichConormal.conormal e C P
          (RiemannianBoundaryGreenTransport.normalizedUpperGreen e C P Qη) t =
        RiemannianNormalizedRobinConormal.normalizedDatum
          e C P η 0 R t := by
  dsimp only
  let R := fun t ↦ -(∑ j,
    RiemannianNormalizedRobinConormal.physicalRow e C P j t *
      D.Q.firstTrace j t)
  have hrow :=
    SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.localized_conormal_row
      e C P D η hηU Qη hfirstTrace
        (fun j t ↦ RiemannianNormalizedRobinConormal.physicalRow e C P j t)
  have hflux : ∀ᵐ t ∂(volume : Measure ℝ),
      -(∑ j, RiemannianNormalizedRobinConormal.physicalRow e C P j t *
        Qη.firstTrace j t) =
      RiemannianNormalizedRobinConormal.correctedDatum e C P η 0 R t := by
    filter_upwards [hrow] with t ht
    simpa only [RiemannianNormalizedRobinConormal.correctedDatum, R,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] using ht
  exact RiemannianNormalizedRobinConormal.normalized_conormal_eq
    e C P η hηpatch Qη hJη hHη 0 R hflux

/-- The final cutoff can be chosen rather than assumed.  It is supported
simultaneously in the retained Poisson neighborhood and in the unit plateau
of the patch coefficient, remains one near the boundary center, and carries
the complete normalized sourced estimate. -/
theorem PoissonGreenConormalData.exists_normalized_source_cutoff
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (hz₀ : z₀ =
      FullChartBoundaryNormalizedCoefficient.centeredChart e C P P.modelPoint) :
    ∃ η : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D.U ∧
      η =ᶠ[𝓝 z₀] (fun _ ↦ 1) ∧
      (∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      NormalizedSourceEstimate e C P D η := by
  let T := FullChartBoundaryNormalizedCoefficient.centeredChart e C P
  let W : Set CoordinatePlane :=
    interior {x | P.cutoff (T.symm x) = 1}
  have hWopen : IsOpen W := isOpen_interior
  have hanchorCore : P.anchor.val ∈ P.core :=
    P.region_subset_core P.anchor_mem_region
  have hcutModel : P.cutoff =ᶠ[𝓝 P.modelPoint] 1 := by
    simpa only [Patch.modelPoint] using
      P.cutoff_one_on_core P.anchor.val hanchorCore
  have hcutCentered :
      (fun x ↦ P.cutoff (T.symm x)) =ᶠ[𝓝 (T P.modelPoint)] fun _ ↦ 1 := by
    have hT : Tendsto T.symm (𝓝 (T P.modelPoint)) (𝓝 P.modelPoint) := by
      simpa only [Homeomorph.symm_apply_apply] using
        T.symm.continuous.tendsto (T P.modelPoint)
    filter_upwards [hcutModel.comp_tendsto hT] with x hx
    simpa only [Function.comp_apply, Pi.one_apply] using hx
  have hcenterW : T P.modelPoint ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    exact hcutCentered
  let V := D.U ∩ W
  have hVopen : IsOpen V := D.U_open.inter hWopen
  have hcenterV : z₀ ∈ V := by
    refine ⟨D.center_mem_U, ?_⟩
    rw [hz₀]
    exact hcenterW
  obtain ⟨η, _Dη, hη, hηc, hηV, hηone, hηrange, _hDη, _hdη⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := z₀))
      hVopen (singleton_subset_iff.mpr hcenterV)
  have hηU : tsupport η ⊆ D.U := fun _ hx ↦ (hηV hx).1
  have hηpatch (x : CoordinatePlane) (hx : x ∈ tsupport η) :
      P.cutoff
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1 := by
    have hxW : x ∈ W := (hηV hx).2
    have hxSet : x ∈ {y | P.cutoff (T.symm y) = 1} :=
      (interior_subset : W ⊆ {y | P.cutoff (T.symm y) = 1}) hxW
    change P.cutoff (T.symm x) = 1 at hxSet
    simpa only [T] using hxSet
  have hestimate :=
    SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff
      e C P D η hη hηc hηU hηpatch hηrange
  exact ⟨η, hη, hηc, hηU, hηone z₀ (mem_singleton z₀),
    hηpatch, hηrange, hestimate⟩

/-- If the whole compact patch buffer lies in the retained Poisson
neighborhood, the final sourced cutoff can be chosen equal to one near the
centered image of the entire compact physical core.  Consequently the unit
plateaux of a finite patch cover still cover the physical boundary. -/
theorem PoissonGreenConormalData.exists_covering_normalized_source_cutoff
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (hinside : ∀ y ∈ P.buffer,
      FullChartBoundaryNormalizedCoefficient.centeredChart e C P y ∈ D.U) :
    ∃ η : CoordinatePlane → ℝ,
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D.U ∧
      (∀ p ∈ P.core,
        η =ᶠ[𝓝 (FullChartBoundaryNormalizedCoefficient.centeredChart e C P
          (extChartAt (I e) (C.centres P.chartIndex) p))] (fun _ ↦ 1)) ∧
      (∀ x ∈ tsupport η,
        P.cutoff
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x) = 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧
      NormalizedSourceEstimate e C P D η := by
  let T := FullChartBoundaryNormalizedCoefficient.centeredChart e C P
  let chart := extChartAt (I e) (C.centres P.chartIndex)
  let K₀ : Set E := chart '' P.core
  have hK₀ : IsCompact K₀ := P.compact_core.image_of_continuousOn
    ((continuousOn_extChartAt (C.centres P.chartIndex)).mono
      P.core_subset_source)
  let K : Set CoordinatePlane := T '' K₀
  have hK : IsCompact K := hK₀.image T.continuous
  let V : Set E := {y | ∀ᶠ z in 𝓝 y, P.cutoff z = 1}
  have hV : IsOpen V := isOpen_setOfPred_eventually_nhds
  have hK₀V : K₀ ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact P.cutoff_one_on_core p hp
  let W : Set CoordinatePlane := D.U ∩ T.symm ⁻¹' V
  have hW : IsOpen W := D.U_open.inter (hV.preimage T.symm.continuous)
  have hKW : K ⊆ W := by
    rintro _ ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · exact hinside _ (P.model_image_core_subset_buffer ⟨p, hp, rfl⟩)
    · change T.symm (T (chart p)) ∈ V
      rw [T.symm_apply_apply]
      exact hK₀V ⟨p, hp, rfl⟩
  obtain ⟨η, _Dη, hη, hηc, hηW, hηone, hηrange, _hDη, _hdη⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hW hKW
  have hηU : tsupport η ⊆ D.U := fun _ hx ↦ (hηW hx).1
  have hηcore (p : M) (hp : p ∈ P.core) :
      η =ᶠ[𝓝 (T (chart p))] (fun _ ↦ 1) := by
    exact hηone _ ⟨chart p, ⟨p, hp, rfl⟩, rfl⟩
  have hηpatch (x : CoordinatePlane) (hx : x ∈ tsupport η) :
      P.cutoff (T.symm x) = 1 := by
    exact (hηW hx).2.self_of_nhds
  have hestimate :=
    SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff
      e C P D η hη hηc hηU
        (by simpa only [T] using hηpatch) hηrange
  exact ⟨η, hη, hηc, hηU, hηcore,
    (by simpa only [T] using hηpatch), hηrange, hestimate⟩

/-- A cutoff which is eventually one at every centered core point contains
the boundary parameter of every physical core point in its open unit
plateau.  This is the exact set inclusion needed for finite-cover summation. -/
theorem coreBoundary_parameter_mem_covering_plateau
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    (η : CoordinatePlane → ℝ)
    (hηcore : ∀ p ∈ P.core,
      η =ᶠ[𝓝 (FullChartBoundaryNormalizedCoefficient.centeredChart e C P
        (extChartAt (I e) (C.centres P.chartIndex) p))] (fun _ ↦ 1))
    {p : M} (hp : p ∈ P.core) (hpboundary : p ∈ (I e).boundary M) :
    let t := FullChartBoundaryTransition.boundaryCoordinate
      e P.modelPoint (C.centres P.chartIndex) p
    t ∈ FullChartBoundaryParameter.parameterDomain
        e P.modelPoint (C.centres P.chartIndex) ∧
      boundaryPoint t ∈ interior {x | η x = 1} := by
  let c := C.centres P.chartIndex
  let t := FullChartBoundaryTransition.boundaryCoordinate e P.modelPoint c p
  have hsource : p ∈ (chartAt (EuclideanHalfSpace 2) c).source :=
    by simpa only [c, extChartAt_source] using P.core_subset_source hp
  have htD : t ∈ FullChartBoundaryParameter.parameterDomain e P.modelPoint c :=
    FullChartBoundaryTransition.boundaryCoordinate_mem_domain
      e P.modelPoint c P.modelPoint_mem_frontier hsource hpboundary
  have hphysical :
      FullChartBoundaryParameter.physicalPoint e P.modelPoint c t = p :=
    FullChartBoundaryTransition.physicalPoint_boundaryCoordinate
      e P.modelPoint c P.modelPoint_mem_frontier hsource hpboundary
  have hchart := FullChartBoundaryParameter.physicalPoint_coordinates
    e P.modelPoint c htD
  rw [hphysical] at hchart
  let T := FullChartBoundaryNormalizedCoefficient.centeredChart e C P
  have hcenter : T (extChartAt (I e) c p) = boundaryPoint t := by
    rw [hchart, FullChartBoundaryParameter.linePoint_eq_inverse_affine]
    exact T.apply_symm_apply (boundaryPoint t)
  refine ⟨htD, mem_interior_iff_mem_nhds.mpr ?_⟩
  have hevent : ∀ᶠ x in 𝓝 (boundaryPoint t), η x = 1 := by
    rw [← hcenter]
    filter_upwards [hηcore p hp] with x hx
    simpa using hx
  exact hevent

/-- The normalized sourced packet is a literal admissible input to the
reverse weak Rellich theorem.  Since its Dirichlet trace is zero, its
normalized tangential trace vanishes, leaving a bound for the normalized
normal trace by the two bulk first-order masses and the sourced bound. -/
theorem NormalizedSourceEstimateAt.exists_normal_trace_bound_with_constant
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    (C₁ C₀ : ℝ)
    (hRellich : RiemannianBoundaryGreenTransport.UniformNormalizedNormalEstimate
      e C P C₁)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hηc : HasCompactSupport η)
    (h : NormalizedSourceEstimateAt e C P D η C₀) :
    let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
      (coordinateAxis i) (coordinateAxis j)
    let K := tsupport D.a ∩ upperHalfPlane
    let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
      (S.indicator ρ)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
    let R := K.indicator (fun x ↦ D.a x * rawSource x)
    ∃ Qη : UpperGreenW22Data
        (mulValue η (fun x ↦ D.χ x * v x))
        (mulFirst η (fun x ↦ D.χ x * v x) q)
        (mulSecond η (fun x ↦ D.χ x * v x) q r),
      Qη.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) ∧
      Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) ∧
      (∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t) ∧
      (∀ i, tsupport (mulFirst η (fun x ↦ D.χ x * v x) q i) ⊆ tsupport η) ∧
      (∀ i j, tsupport (mulSecond η (fun x ↦ D.χ x * v x) q r i j) ⊆
        tsupport η) ∧
      (1 / 2 : ℝ) *
          (∫ t, RiemannianBoundaryGreenTransport.normalizedFirstTrace
            e C P Qη 0 t ^ 2) ≤
        C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2 ∂ν) +
          (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2 ∂ν)) +
        RiemannianRellichSourceNorm.factor e C P *
          (2 * ((∫ x, (R x)^2 ∂ν) +
            C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2 ∂ν) +
              ∑ i, ∫ x in tsupport η, (q i x)^2 ∂ν))) := by
  unfold NormalizedSourceEstimateAt at h
  dsimp only at h ⊢
  obtain ⟨Qη, hvalue, htangent, hfirstTrace, hvalueSupport,
    hfirstSupport, hsecondSupport, _hsourceMem, hsourceBound⟩ := h
  have hzero : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ tsupport η →
      mulValue η (fun x ↦ D.χ x * v x) x = 0 ∧
      (∀ i, mulFirst η (fun x ↦ D.χ x * v x)
        (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)) i x = 0) ∧
      ∀ i j, mulSecond η (fun x ↦ D.χ x * v x)
        (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
        (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
          (coordinateAxis i) (coordinateAxis j)) i j x = 0 := by
    exact .of_forall fun x hx ↦
      ⟨image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hvalueSupport hs)),
        fun i ↦ image_eq_zero_of_notMem_tsupport (fun hs ↦ hx (hfirstSupport i hs)),
        fun i j ↦ image_eq_zero_of_notMem_tsupport
          (fun hs ↦ hx (hsecondSupport i j hs))⟩
  have hR := hRellich Qη hηc hzero
  have hnormalizedTangent :
      RiemannianBoundaryGreenTransport.normalizedFirstTrace e C P Qη 1
        =ᵐ[volume] (0 : ℝ → ℝ) :=
    BoundaryMatrixGreenTransport.normalizedFirstTrace_one_zero
      (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P)
      (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix_zero_zero_pos
        e C P) Qη htangent
  have hnormalizedTangentIntegral :
      (∫ t, RiemannianBoundaryGreenTransport.normalizedFirstTrace
        e C P Qη 1 t ^ 2) = 0 := by
    rw [integral_congr_ae (hnormalizedTangent.mono fun _ ht ↦
      congrArg (fun y : ℝ ↦ y ^ 2) ht)]
    simp
  refine ⟨Qη, hvalue, htangent, hfirstTrace,
    hfirstSupport, hsecondSupport, ?_⟩
  have hbase :
      (1 / 2 : ℝ) *
          (∫ t, RiemannianBoundaryGreenTransport.normalizedFirstTrace
            e C P Qη 0 t ^ 2) ≤
        C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x)
              (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))) 0 x ^ 2 ∂ν) +
          (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x)
              (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))) 1 x ^ 2 ∂ν)) +
        ∫ x, RiemannianRellichSourceNorm.source e C P
          (mulFirst η (fun x ↦ D.χ x * v x)
            (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)))
          (mulSecond η (fun x ↦ D.χ x * v x)
            (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
            (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
              (coordinateAxis i) (coordinateAxis j))) x ^ 2 ∂ν := by
    rw [hnormalizedTangentIntegral, mul_zero, zero_add] at hR
    simpa only [RiemannianRellichSourceNorm.source] using hR
  exact hbase.trans (add_le_add (le_refl _) hsourceBound)

/-- Existential compatibility wrapper for callers that do not retain the
geometry-first constants. -/
theorem NormalizedSourceEstimate.exists_normal_trace_bound
    (C : CountableChartCover (M := M) (I e)) (P : Patch (I e) C)
    (hcut : ∀ x, P.cutoff x ∈ Icc (0 : ℝ) 1)
    {err : ℝ} (herr : 0 ≤ err)
    (hclose : ∀ x ∈ P.buffer, ∀ i j : Fin 2,
      ‖RiemannianBoundaryFrozenNormalizer.boundaryFluxMatrixAt e C P x i j -
        RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P i j‖ ≤ err)
    (hsmall : WholePlaneWeakW22NormalizedIdentityEstimate.identityAbsorptionConstant *
      (ConjugateMetricMatrix.boundaryNormalizationErrorConstant
        (RiemannianBoundaryFrozenNormalizer.frozenBoundaryFluxMatrix e C P) * err) ≤
          1 / 2)
    {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e (C.centres P.chartIndex) P.modelPoint
      S ρ G v J z₀ s)
    (η : CoordinatePlane → ℝ) (hηc : HasCompactSupport η)
    (h : NormalizedSourceEstimate e C P D η) :
    let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
      (coordinateAxis i) (coordinateAxis j)
    let K := tsupport D.a ∩ upperHalfPlane
    let rawSource := fun x ↦ area (I e) (b e) (C.centres P.chartIndex)
      ((extChartAt (I e) (C.centres P.chartIndex)).symm
        ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x)) *
      (S.indicator ρ)
        ((extChartAt (I e) (C.centres P.chartIndex)).symm
          ((FullChartBoundaryNormalizedCoefficient.centeredChart e C P).symm x))
    let R := K.indicator (fun x ↦ D.a x * rawSource x)
    ∃ (C₁ C₀ : ℝ) (Qη : UpperGreenW22Data
        (mulValue η (fun x ↦ D.χ x * v x))
        (mulFirst η (fun x ↦ D.χ x * v x) q)
        (mulSecond η (fun x ↦ D.χ x * v x) q r)),
      0 ≤ C₁ ∧ 0 ≤ C₀ ∧
      Qη.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) ∧
      Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) ∧
      (∀ i t, Qη.firstTrace i t =
        η (boundaryPoint t) * D.Q.firstTrace i t +
          fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
            D.Q.valueTrace t) ∧
      (∀ i, tsupport (mulFirst η (fun x ↦ D.χ x * v x) q i) ⊆ tsupport η) ∧
      (∀ i j, tsupport (mulSecond η (fun x ↦ D.χ x * v x) q r i j) ⊆
        tsupport η) ∧
      (1 / 2 : ℝ) *
          (∫ t, RiemannianBoundaryGreenTransport.normalizedFirstTrace
            e C P Qη 0 t ^ 2) ≤
        C₁ * ((∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 0 x ^ 2 ∂ν) +
          (∫ x, RiemannianBoundaryGreenTransport.normalizedUpperFirst
            e C P (mulFirst η (fun x ↦ D.χ x * v x) q) 1 x ^ 2 ∂ν)) +
        RiemannianRellichSourceNorm.factor e C P *
          (2 * ((∫ x, (R x)^2 ∂ν) +
            C₀ * ((∫ x in tsupport η, (D.χ x * v x)^2 ∂ν) +
              ∑ i, ∫ x in tsupport η, (q i x)^2 ∂ν))) := by
  unfold NormalizedSourceEstimate at h
  dsimp only at h ⊢
  obtain ⟨C₀, hC₀, hAt⟩ := h
  obtain ⟨C₁, hC₁, hRellich⟩ :=
    RiemannianBoundaryGreenTransport.exists_uniformNormalizedNormalEstimate
      e C P hcut herr hclose hsmall
  obtain ⟨Qη, hvalue, htangent, hfirstTrace, hfirstSupport,
    hsecondSupport, hbound⟩ :=
    NormalizedSourceEstimateAt.exists_normal_trace_bound_with_constant
      e C P C₁ C₀ hRellich D η hηc hAt
  exact ⟨C₁, C₀, Qη, hC₁, hC₀, hvalue, htangent,
    hfirstTrace, hfirstSupport, hsecondSupport, hbound⟩

end SteklovLean.RiemannianPoissonGreenNormalizedRellich

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff_with_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_source_of_cutoff_with_constant

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.localized_conormal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.localized_conormal_row

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_conormal_eq_physicalRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.normalized_conormal_eq_physicalRow

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.exists_normalized_source_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.exists_normalized_source_cutoff

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.exists_covering_normalized_source_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.PoissonGreenConormalData.exists_covering_normalized_source_cutoff

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.coreBoundary_parameter_mem_covering_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.coreBoundary_parameter_mem_covering_plateau

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.NormalizedSourceEstimate.exists_normal_trace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.NormalizedSourceEstimate.exists_normal_trace_bound

/-- info: 'SteklovLean.RiemannianPoissonGreenNormalizedRellich.NormalizedSourceEstimateAt.exists_normal_trace_bound_with_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenNormalizedRellich.NormalizedSourceEstimateAt.exists_normal_trace_bound_with_constant
