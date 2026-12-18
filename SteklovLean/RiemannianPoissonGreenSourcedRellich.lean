module

public import SteklovLean.RiemannianFixedZeroTracePoissonGreen
public import SteklovLean.HalfSpaceFluxCutoffSourcedBound
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceGreenCompactCutoff
public import SteklovLean.HalfSpaceGreenTangentialTrace

@[expose] public section

/-!
# Sourced Rellich localization of a retained Poisson Green packet

A second cutoff is chosen inside the neighborhood where the retained
zero-Dirichlet Green carrier satisfies its physical Poisson equation.  The
generic sourced cutoff estimate then applies to that same carrier.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianPoissonGreenSourcedRellich

open FullChartAffineWeakJet AffineHaarWeakTransport
open InvariantFieldChartLimits RiemannianChartFlux RiemannianChartArea
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceGreenMultiplier HalfSpaceLocalFluxDivergence
open RiemannianFixedZeroTracePoissonGreen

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
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)
local notation "ν" => volume.restrict upperHalfPlane

variable [RiemannianBundle (fun p : M ↦ TangentSpace (I e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace (I e) p)]
  [IsContMDiffRiemannianBundle (I e) 1 E (fun p : M ↦ TangentSpace (I e) p)]

/-- The retained Poisson Green packet admits a geometry-selected outer
cutoff and a sourced Rellich bound.  The packet itself supplies the global
`L²` membership of its literal localized physical source. -/
theorem PoissonGreenConormalData.exists_sourced_rellich_cutoff
    {c : M} {z : E} {S : Set M} {ρ : M → ℝ}
    {G : ∀ p : M, TangentSpace (I e) p →L[ℝ] ℝ}
    {v : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {z₀ : CoordinatePlane} {s : ℝ}
    (D : PoissonGreenConormalData e c z S ρ G v J z₀ s) :
    let q := fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i)
    let r := fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
      (coordinateAxis i) (coordinateAxis j)
    let A := fun i j x ↦ D.a x * fluxCoeff (I e) (b e) c i j
      ((extChartAt (I e) c).symm ((T z).symm x))
    let K := tsupport D.a ∩ upperHalfPlane
    let rawSource := fun x ↦ area (I e) (b e) c
      ((extChartAt (I e) c).symm ((T z).symm x)) *
      (S.indicator ρ) ((extChartAt (I e) c).symm ((T z).symm x))
    let R := K.indicator (fun x ↦ D.a x * rawSource x)
    ∃ (η : CoordinatePlane → ℝ) (C : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ D.U ∧
      η =ᶠ[𝓝 z₀] (fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧ 0 ≤ C ∧
      (∃ Qη : UpperGreenW22Data
          (mulValue η (fun x ↦ D.χ x * v x))
          (mulFirst η (fun x ↦ D.χ x * v x) q)
          (mulSecond η (fun x ↦ D.χ x * v x) q r),
        Qη.valueTrace =ᵐ[volume] (0 : ℝ → ℝ) ∧
        Qη.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) ∧
        ∀ i t, Qη.firstTrace i t =
          η (boundaryPoint t) * D.Q.firstTrace i t +
            fderiv ℝ η (boundaryPoint t) (coordinateAxis i) *
              D.Q.valueTrace t) ∧
      tsupport (mulValue η (fun x ↦ D.χ x * v x)) ⊆ tsupport η ∧
      (∀ i, tsupport (mulFirst η (fun x ↦ D.χ x * v x) q i) ⊆ tsupport η) ∧
      (∀ i j, tsupport (mulSecond η (fun x ↦ D.χ x * v x) q r i j) ⊆
        tsupport η) ∧
      MemLp (divergence A
        (mulFirst η (fun x ↦ D.χ x * v x) q)
        (mulSecond η (fun x ↦ D.χ x * v x) q r)) 2 ν ∧
      (∫ x, (divergence A
        (mulFirst η (fun x ↦ D.χ x * v x) q)
        (mulSecond η (fun x ↦ D.χ x * v x) q r) x)^2 ∂ν) ≤
        2 * ((∫ x, (R x)^2 ∂ν) +
          C * ((∫ x in tsupport η, (D.χ x * v x)^2 ∂ν) +
            ∑ i, ∫ x in tsupport η, (q i x)^2 ∂ν)) := by
  have hsource := D.source_memLp
  dsimp only at hsource ⊢
  obtain ⟨η, _Dη, hη, hηc, hηU, hηone, hηrange, _hDη, _hdη⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff (isCompact_singleton (x := z₀))
      D.U_open (singleton_subset_iff.mpr D.center_mem_U)
  obtain ⟨C, hC, hbound⟩ :=
    HalfSpaceFluxCutoffSourcedBound.exists_uniform_bound
      (fun i j x ↦ D.a x * fluxCoeff (I e) (b e) c i j
        ((extChartAt (I e) c).symm ((T z).symm x)))
      D.coefficient_regular η hη hηc (fun x ↦ (hηrange x).2.2)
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
  refine ⟨η, C, hη, hηc, hηU, hηone z₀ (mem_singleton z₀), hηrange, hC,
    ⟨Qη, hvalueZero, htangentZero, hfirstTrace⟩,
    hvalueSupport, hfirstSupport, hsecondSupport, ?_⟩
  exact hbound (fun x ↦ D.χ x * v x)
    (fun i ↦ LocalWeakSecondCutoff.first D.χ v (J i) (coordinateAxis i))
    (fun i j ↦ LocalWeakSecondCutoff.second D.χ v (J i) (J j) (D.H i j)
      (coordinateAxis i) (coordinateAxis j))
    ((tsupport D.a ∩ upperHalfPlane).indicator (fun x ↦ D.a x *
      (area (I e) (b e) c
        ((extChartAt (I e) c).symm ((T z).symm x)) *
        (S.indicator ρ) ((extChartAt (I e) c).symm ((T z).symm x)))))
    D.Q.value_memLp D.Q.first_memLp hsource D.U hηU D.formula.1

end SteklovLean.RiemannianPoissonGreenSourcedRellich

/-- info: 'SteklovLean.RiemannianPoissonGreenSourcedRellich.PoissonGreenConormalData.exists_sourced_rellich_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPoissonGreenSourcedRellich.PoissonGreenConormalData.exists_sourced_rellich_cutoff
