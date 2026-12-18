module

public import SteklovLean.FullChartBoundaryConormalLocalization
public import SteklovLean.RiemannianBoundaryPieceL2
public import SteklovLean.RiemannianChartConormal
public import SteklovLean.FullChartGlobalBoundaryMeasure
public import SteklovLean.FullChartGlobalZeroTraceLocal
public import SteklovLean.FiniteL2Gluing

@[expose] public section

/-!
# Returning intrinsic conormal coefficients to physical boundary L²

On the compact core of a boundary patch, either coordinate component of the
actual unit conormal is a bounded multiplier.  After a compact localization
inside the valid parameter domain, multiplication followed by the intrinsic
line-to-piece transport gives a bounded map into the canonical physical
boundary `L²`.  Its representative is exactly the chosen conormal component
times the original line field on the patch core.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Function Filter
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.RiemannianBoundaryConormalReturn

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover
open FullChartAffineWeakJet FullChartGlobalZeroTraceLocal
open FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartGlobalBoundaryMeasure RiemannianGlobalBoundaryMeasure
open RiemannianBoundaryPieceL2 RiemannianChartConormal
open FullChartBoundaryConormalLocalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M)
    ((𝓡∂ 2).transContinuousLinearEquiv e))
  (g : ContMDiffRiemannianMetric
    ((𝓡∂ 2).transContinuousLinearEquiv e) 1 E
    (fun p : M ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) p))
  (hboundary : IsCompact
    (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))

abbrev I := (𝓡∂ 2).transContinuousLinearEquiv e
abbrev b := halfSpaceBasis e
local notation "ν" => boundaryMeasure e C g hboundary

/-- Geometry returns either coordinate first-derivative slot to the physical
boundary core, multiplying it by the corresponding component of the genuine
outward unit conormal for the prescribed intrinsic metric. -/
theorem exists_conormalSlotReturn
    (P : Patch (I e) C) (j : Fin 2) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    ∃ R : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
        BoundaryL2 e C g hboundary,
      ∀ (v : Lp ℝ 2 (volume : Measure ℝ)) (q : ℝ → ℝ),
        (v : ℝ → ℝ) =ᵐ[volume] q →
        (R v : M → ℝ) =ᵐ[ν] (coreBoundary e C P).indicator
          (fun p ↦ conormalCoeff (I e) (b e) (C.centres P.chartIndex) j p *
            q (boundaryCoordinate e P.modelPoint
              (C.centres P.chartIndex) p)) := by
  intro instMetric
  let _ : IsContMDiffRiemannianBundle (I e) 1 E
      (fun p : M ↦ TangentSpace (I e) p) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  obtain ⟨ψ, hψ, hψc, hψD, hψone, -⟩ :=
    exists_boundary_cutoff e P.modelPoint (C.centres P.chartIndex)
      P.modelPoint_mem_frontier (isCompact_coreParameters e C P)
      (coreParameters_subset_domain e C P)
  let k : ℝ → ℝ := fun t ↦ ψ t *
    conormalCoeff (I e) (b e) (C.centres P.chartIndex) j
      (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
  have hkdiff : ContDiff ℝ 1 k := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ parameterDomain e P.modelPoint (C.centres P.chartIndex)
    · exact (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.mul
        ((contMDiffAt_conormalCoeff (I e) (b e) (C.centres P.chartIndex)
          (physicalPoint e P.modelPoint (C.centres P.chartIndex) t)
          (physicalPoint_mem_source e P.modelPoint (C.centres P.chartIndex) ht) j).comp
            t (contMDiffAt_physicalPoint e P.modelPoint
              (C.centres P.chartIndex) P.modelPoint_mem_frontier ht)).contDiffAt
    · have hs : t ∉ tsupport ψ := fun h ↦ ht (hψD h)
      have he : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hs
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with u hu
      simp only [k, hu, Pi.zero_apply, zero_mul]
  have hkcont : Continuous k := hkdiff.continuous
  have hkc : HasCompactSupport k := hψc.mul_right
  have hk : MemLp k ⊤ volume :=
    hkcont.memLp_top_of_hasCompactSupport hkc volume
  let K : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ 2 2 (hk.toLp k)
  obtain ⟨T, _B, _hB, _hbound, hT⟩ := exists_lineToPiece
    e C g hboundary P.modelPoint (C.centres P.chartIndex)
      P.modelPoint_mem_frontier (isCompact_coreBoundary e C P)
      (coreBoundary_subset_source e C P) (fun _ hp ↦ hp.2)
  let Z := FiniteL2Gluing.extend ν
    (isCompact_coreBoundary e C P).measurableSet
    (Subset.refl (coreBoundary e C P))
  refine ⟨Z.comp (T.comp K), ?_⟩
  intro v q hv
  have hK : (K v : ℝ → ℝ) =ᵐ[volume] fun t ↦ k t * q t := by
    filter_upwards [
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (hk.toLp k) v (r := 2),
      hk.coeFn_toLp, hv] with t ht hkt hvt
    exact ht.trans (by
      simp only [hkt, hvt, ContinuousLinearMap.mul_apply'])
  have hpiece := hT (K v) (fun t ↦ k t * q t) hK
  filter_upwards [FiniteL2Gluing.extend_coe_ae ν
      (isCompact_coreBoundary e C P).measurableSet
      (Subset.refl (coreBoundary e C P)) (T (K v)),
    ae_imp_of_ae_restrict hpiece] with p hp hread
  change (Z (T (K v)) : M → ℝ) p = _
  rw [hp]
  by_cases hpS : p ∈ coreBoundary e C P
  · rw [indicator_of_mem hpS, indicator_of_mem hpS, hread hpS]
    dsimp only [comp_apply]
    have hψp : ψ (boundaryCoordinate e P.modelPoint
        (C.centres P.chartIndex) p) = 1 :=
      subset_of_mem_nhdsSet hψone (mem_image_of_mem _ hpS)
    simp only [k, hψp, one_mul,
      physicalPoint_boundaryCoordinate e P.modelPoint
        (C.centres P.chartIndex) P.modelPoint_mem_frontier
        (coreBoundary_subset_source e C P hpS) hpS.2]
  · rw [indicator_of_notMem hpS, indicator_of_notMem hpS]

/-- The two coordinate first traces can be returned at once.  The resulting
physical field is their genuine unit-conormal contraction on the patch core. -/
theorem exists_conormalPairReturn
    (P : Patch (I e) C) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    ∃ R : (Fin 2 → Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ]
        BoundaryL2 e C g hboundary,
      ∀ (v : Fin 2 → Lp ℝ 2 (volume : Measure ℝ))
        (q : Fin 2 → ℝ → ℝ),
        (∀ j, (v j : ℝ → ℝ) =ᵐ[volume] q j) →
        (R v : M → ℝ) =ᵐ[ν] (coreBoundary e C P).indicator
          (fun p ↦ ∑ j, conormalCoeff (I e) (b e)
            (C.centres P.chartIndex) j p *
              q j (boundaryCoordinate e P.modelPoint
                (C.centres P.chartIndex) p)) := by
  intro instMetric
  classical
  choose R hR using fun j ↦ exists_conormalSlotReturn e C g hboundary P j
  let A : (Fin 2 → Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ]
      BoundaryL2 e C g hboundary :=
    ∑ j, (R j).comp (ContinuousLinearMap.proj j)
  refine ⟨A, ?_⟩
  intro v q hv
  have hread : ∀ᵐ p ∂ν, ∀ j,
      (R j (v j) : M → ℝ) p =
        (coreBoundary e C P).indicator
          (fun x ↦ conormalCoeff (I e) (b e)
            (C.centres P.chartIndex) j x *
              q j (boundaryCoordinate e P.modelPoint
                (C.centres P.chartIndex) x)) p :=
    ae_all_iff.mpr (fun j ↦ hR j (v j) (q j) (hv j))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ R j (v j)), hread]
    with p hp hreadp
  change ((∑ j, R j (v j) : BoundaryL2 e C g hboundary) : M → ℝ) p = _
  rw [hp]
  by_cases hpS : p ∈ coreBoundary e C P
  · simp only [indicator_of_mem hpS, Finset.sum_apply, hreadp]
  · simp only [indicator_of_notMem hpS, Finset.sum_apply, hreadp,
      Finset.sum_const_zero]

/-- A finite family of patchwise pairs has one bounded return map into the
physical boundary space.  Its displayed representative is the finite sum of
the exact unit-conormal contractions, each extended by zero from its patch
core. -/
theorem exists_conormalFamilyReturn {r : ℕ}
    (P : Fin r → Patch (I e) C) :
    let _ : RiemannianBundle (fun p : M ↦ TangentSpace (I e) p) :=
      ⟨g.toRiemannianMetric⟩
    ∃ R : (Fin r → Fin 2 → Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ]
        BoundaryL2 e C g hboundary,
      ∀ (v : Fin r → Fin 2 → Lp ℝ 2 (volume : Measure ℝ))
        (q : Fin r → Fin 2 → ℝ → ℝ),
        (∀ i j, (v i j : ℝ → ℝ) =ᵐ[volume] q i j) →
        (R v : M → ℝ) =ᵐ[ν] fun p ↦ ∑ i,
          (coreBoundary e C (P i)).indicator
            (fun x ↦ ∑ j, conormalCoeff (I e) (b e)
              (C.centres (P i).chartIndex) j x *
                q i j (boundaryCoordinate e (P i).modelPoint
                  (C.centres (P i).chartIndex) x)) p := by
  intro instMetric
  classical
  choose R hR using fun i ↦ exists_conormalPairReturn e C g hboundary (P i)
  let A : (Fin r → Fin 2 → Lp ℝ 2 (volume : Measure ℝ)) →L[ℝ]
      BoundaryL2 e C g hboundary :=
    ∑ i, (R i).comp (ContinuousLinearMap.proj i)
  refine ⟨A, ?_⟩
  intro v q hv
  have hread : ∀ᵐ p ∂ν, ∀ i,
      (R i (v i) : M → ℝ) p =
        (coreBoundary e C (P i)).indicator
          (fun x ↦ ∑ j, conormalCoeff (I e) (b e)
            (C.centres (P i).chartIndex) j x *
              q i j (boundaryCoordinate e (P i).modelPoint
                (C.centres (P i).chartIndex) x)) p :=
    ae_all_iff.mpr (fun i ↦ hR i (v i) (q i) (hv i))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ R i (v i)), hread]
    with p hp hreadp
  simp only [A, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [hp]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ ↦ hreadp i)

end SteklovLean.RiemannianBoundaryConormalReturn

/-- info: 'SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalSlotReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalSlotReturn

/-- info: 'SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalPairReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalPairReturn

/-- info: 'SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalFamilyReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryConormalReturn.exists_conormalFamilyReturn
