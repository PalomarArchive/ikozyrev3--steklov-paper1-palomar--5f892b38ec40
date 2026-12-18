module

public import SteklovLean.FullChartPoissonFiniteTrace
public import SteklovLean.FullChartBoundaryCircleToPiece
public import SteklovLean.FiniteL2Gluing

@[expose] public section

/-!
# Returning finite Poisson boundary values to the physical boundary
-/

noncomputable section

open Manifold Set Function Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal BigOperators

namespace SteklovLean.FullChartPoissonBoundaryReturn

open BoundaryInteriorAtlas FullChartFiniteBoundaryCover ImmersionCoordinates
open FullChartBoundaryPartition FullChartBoundaryParameter FullChartBoundaryTransition
open FullChartBoundaryLineLocalization
open FullChartGlobalBoundaryMeasure FullChartBoundaryCircleToPiece
open BoundaryRealL2 BoundaryLinePeriodization BoundaryInverseParameter
open FullChartH32PoissonApproximation FullChartH32PoissonPlateauPush
open FullChartPoissonFiniteTrace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (hboundary : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary M))
  {r : ℕ} (P : Fin r → Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)
  (Q : Partition ((𝓡∂ 2).transContinuousLinearEquiv e) C P)
  (R : Plateau Q)

local notation "ν" => boundaryMeasure e C F hboundary
local notation "X" => BoundaryL2 e C F hboundary

/-- A bounded circle-to-boundary return supported on one physical patch core. -/
theorem exists_globalCircleReturn {scale : ℝ} (hscale : 0 < scale) (i : Fin r)
    (hwindow : boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi)) :
    ∃ T : CircleL2 →L[ℝ] X, ∀ (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P i)).indicator
          (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) := by
  let S := coreBoundary e C (P i)
  have hS : IsCompact S := isCompact_coreBoundary e C (P i)
  obtain ⟨T, B, hB, hTbound, hT⟩ := exists_circleToPiece e C F hboundary
    (P i).modelPoint (C.centres (P i).chartIndex) (P i).modelPoint_mem_frontier
      hS (coreBoundary_subset_source e C (P i)) (fun _ hp ↦ hp.2) hscale hwindow
  let Z := FiniteL2Gluing.extend ν hS.measurableSet (Subset.refl S)
  refine ⟨Z.comp T, fun w q hw ↦ ?_⟩
  have hlocal := hT w q hw
  filter_upwards [FiniteL2Gluing.extend_coe_ae ν hS.measurableSet
      (Subset.refl S) (T w), ae_imp_of_ae_restrict hlocal] with p hp hread
  change (Z (T w) : M → ℝ) p = _
  rw [hp]
  change S.indicator (T w : M → ℝ) p =
    S.indicator (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) p
  by_cases hpmem : p ∈ S
  · simp only [indicator_of_mem hpmem, hread hpmem]
  · simp only [indicator_of_notMem hpmem]

/-- On the physical boundary, the returned explicit line representative is exactly one finite
plateau Poisson summand. -/
theorem indicator_finitePoissonBoundaryLine_eq_surface
    {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale)
    (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ) (i : Fin r)
    (hwindow : boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi))
    {p : M} (hpboundary : p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M) :
    (coreBoundary e C (P i)).indicator
        (finitePoissonBoundaryLine e C P Q R ha scale g N i ∘
          boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)) p =
      surfacePlateauLocalPoisson e C P Q R ha scale g N i p := by
  by_cases hp : p ∈ coreBoundary e C (P i)
  · rw [indicator_of_mem hp]
    let t := boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) p
    let θ := angleParameter scale t
    have htD : t ∈ parameterDomain e (P i).modelPoint (C.centres (P i).chartIndex) :=
      boundaryCoordinate_mem_domain e (P i).modelPoint (C.centres (P i).chartIndex)
        (P i).modelPoint_mem_frontier (coreBoundary_subset_source e C (P i) hp) hpboundary
    have htW : t ∈ Ioc (-scale * Real.pi) (scale * Real.pi) :=
      hwindow ⟨p, hp, rfl⟩
    have hparam : parameter scale θ = t := parameter_angleParameter hscale htW
    have hpoint : physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t = p :=
      physicalPoint_boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)
        (P i).modelPoint_mem_frontier (coreBoundary_subset_source e C (P i) hp) hpboundary
    have hsurface := surfacePlateauLocalPoisson_parameter e C P Q R ha hscale g N i θ
      (hparam ▸ htD) (hparam ▸ hpoint ▸ hp.1)
    dsimp only [Function.comp_apply, finitePoissonBoundaryLine]
    rw [lineWeight_apply e (P i).modelPoint (C.centres (P i).chartIndex) (R.cutoff i) htD]
    simpa only [hparam, hpoint] using hsurface.symm
  · rw [indicator_of_notMem hp]
    exact (notMem_support.mp fun hs ↦ hp
      ⟨(P i).region_subset_core
        (surfacePlateauLocalPoisson_support e C P Q R ha scale g N i
          (subset_tsupport _ hs)), hpboundary⟩).symm

/-- One bounded return operator simultaneously realizes every finite Poisson boundary summand and
preserves its Fourier-truncation convergence. -/
theorem exists_return_finitePoisson
    {a scale : ℝ} (ha : 0 < a) (hscale : 0 < scale) (i : Fin r)
    (hwindow : boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi)) :
    ∃ T : CircleL2 →L[ℝ] X,
      (∀ (g : FiniteCircleSobolevSynthesis.Data r (3 / 2)) (N : ℕ),
        (T (plateauCircleMultiplier e C P Q R scale i
          (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (ProductCollarH32PoissonApproximation.poissonTrunc (g i) N))) : M → ℝ)
          =ᵐ[ν] surfacePlateauLocalPoisson e C P Q R ha scale g N i) ∧
      ∀ g : FiniteCircleSobolevSynthesis.Data r (3 / 2),
        Tendsto (fun N ↦ T (plateauCircleMultiplier e C P Q R scale i
          (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (ProductCollarH32PoissonApproximation.poissonTrunc (g i) N)))) atTop
          (𝓝 (T (plateauCircleMultiplier e C P Q R scale i
            (FiniteCircleSobolevSynthesis.circleSynthesis
              (by norm_num : (0 : ℝ) ≤ 3 / 2) (g i))))) := by
  obtain ⟨T, hT⟩ := exists_globalCircleReturn e C F hboundary P hscale i hwindow
  refine ⟨T, ?_, ?_⟩
  · intro g N
    have hreturned := hT _ (finitePoissonBoundaryLine e C P Q R ha scale g N i)
      (plateauCircleMultiplier_poissonTrunc_coe_ae e C P Q R ha hscale g N i)
    have hpboundary : ∀ᵐ p ∂ν,
        p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
      rw [← (boundaryMeasure_spec e C F hboundary).2.1]
      exact ae_restrict_mem
        (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞)
          (by simp)).measurableSet
    filter_upwards [hreturned, hpboundary] with p hreturnedp hp
    exact hreturnedp.trans
      (indicator_finitePoissonBoundaryLine_eq_surface e C P Q R
        ha hscale g N i hwindow hp)
  · intro g
    exact T.continuous.continuousAt.tendsto.comp
      (tendsto_plateauCircleMultiplier_poissonTrunc e C P Q R scale g i)

/-- Any return operator with the preceding geometric reading sends one true localized datum back
to the corresponding physical partition summand. -/
theorem globalCircleReturn_localData_ae
    {scale : ℝ} (i : Fin r)
    (T : CircleL2 →L[ℝ] X)
    (hT : ∀ (w : CircleL2) (q : ℝ → ℝ),
      (w : AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] q ∘ parameter scale →
      (T w : M → ℝ) =ᵐ[ν]
        (coreBoundary e C (P i)).indicator
          (q ∘ boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)))
    (A : FullChartPhysicalSobolevSpace.Localization e C F hboundary P Q scale)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) :
    (T (FiniteCircleSobolevSynthesis.circleSynthesis
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
      (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)) : M → ℝ) =ᵐ[ν]
        fun p ↦ Q.weights i p *
          (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v : M → ℝ) p := by
  let qphys : M → ℝ := A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v
  let qline : ℝ → ℝ := fun t ↦ FullChartBoundaryLocalizationSystem.weight e C P Q i t *
    qphys (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex) t)
  have hcircle :
      (FiniteCircleSobolevSynthesis.circleSynthesis
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure] qline ∘ parameter scale := by
    have hread := A.local_reading (by norm_num : (0 : ℝ) ≤ 3 / 2) v qphys .rfl i
    change
      (FiniteCircleSobolevSynthesis.circleSynthesis
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) :
          AddCircle (2 * Real.pi) → ℝ) =ᵐ[CircleMeasure]
        fun θ ↦ FullChartBoundaryLocalizationSystem.weight e C P Q i (parameter scale θ) *
          qphys (physicalPoint e (P i).modelPoint (C.centres (P i).chartIndex)
            (parameter scale θ)) at hread
    exact hread
  have hreturned := hT _ qline hcircle
  have hpboundary : ∀ᵐ p ∂ν,
      p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
    rw [← (boundaryMeasure_spec e C F hboundary).2.1]
    exact ae_restrict_mem
      (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞)
        (by simp)).measurableSet
  filter_upwards [hreturned, hpboundary] with p hreturnedp hpboundaryp
  rw [hreturnedp]
  by_cases hp : p ∈ coreBoundary e C (P i)
  · rw [indicator_of_mem hp]
    dsimp only [qline, qphys, Function.comp_apply]
    have hw := FullChartBoundaryLocalizationSystem.physical_reading_weight
      e C P Q i hpboundaryp
    rw [indicator_of_mem (coreBoundary_subset_source e C (P i) hp), Function.comp_apply] at hw
    rw [hw]
    rw [physicalPoint_boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex)
      (P i).modelPoint_mem_frontier (coreBoundary_subset_source e C (P i) hp) hpboundaryp]
  · rw [indicator_of_notMem hp]
    have hw : Q.weights i p = 0 := notMem_support.mp fun hs ↦ hp
      ⟨Q.support_subset_core i (subset_tsupport _ hs), hpboundaryp⟩
    rw [hw, zero_mul]

set_option maxHeartbeats 1000000 in
/-- The physical boundary values of the finite geometric Poisson sums converge in genuine
boundary `L²` to the original physical `H³/²` datum.  The return operators and their readings are
constructed from the same finite charts and common scale. -/
theorem exists_tendsto_finitePoissonBoundarySum
    {scale : ℝ} (hscale : 0 < scale)
    (hwindow : ∀ i, boundaryCoordinate e (P i).modelPoint (C.centres (P i).chartIndex) ''
      coreBoundary e C (P i) ⊆ Ioc (-scale * Real.pi) (scale * Real.pi))
    (A : FullChartPhysicalSobolevSpace.Localization e C F hboundary P Q scale)
    (a : Fin r → ℝ) (ha : ∀ i, 0 < a i)
    (v : A.Space (by norm_num : (0 : ℝ) ≤ 3 / 2)) :
    ∃ T : Fin r → CircleL2 →L[ℝ] X,
      Tendsto (fun N ↦ ∑ i, T i (plateauCircleMultiplier e C P Q R scale i
        (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (ProductCollarH32PoissonApproximation.poissonTrunc
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) atTop
        (𝓝 (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v)) ∧
      ∀ N,
        ((show X from ∑ i, T i (plateauCircleMultiplier e C P Q R scale i
          (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (ProductCollarH32PoissonApproximation.poissonTrunc
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) : M → ℝ)
            =ᵐ[ν] finitePoissonScalar e C P Q R a ha scale
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N := by
  choose T hT using fun i ↦ exists_globalCircleReturn e C F hboundary P hscale i (hwindow i)
  refine ⟨T, ?_, ?_⟩
  · have hcomponent (i : Fin r) :
        Tendsto (fun N ↦ T i (plateauCircleMultiplier e C P Q R scale i
          (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (ProductCollarH32PoissonApproximation.poissonTrunc
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) atTop
          (𝓝 (T i (FiniteCircleSobolevSynthesis.circleSynthesis
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)))) := by
      have h := (T i).continuous.continuousAt.tendsto.comp
        (tendsto_plateauCircleMultiplier_poissonTrunc e C P Q R scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) i)
      rw [plateauCircleMultiplier_localData e C F P Q R hboundary A v i] at h
      exact h
    have hsum := tendsto_finsetSum Finset.univ (fun i _ ↦ hcomponent i)
    have hlimit :
        (∑ i, T i (FiniteCircleSobolevSynthesis.circleSynthesis
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i))) =
          A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v := by
      apply Lp.ext
      have hlocal : ∀ i, (T i (FiniteCircleSobolevSynthesis.circleSynthesis
          (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i)) : M → ℝ) =ᵐ[ν]
          fun p ↦ Q.weights i p *
            (A.physical (by norm_num : (0 : ℝ) ≤ 3 / 2) v : M → ℝ) p :=
        fun i ↦ globalCircleReturn_localData_ae e C F hboundary P Q i (T i) (hT i) A v
      have hpboundary : ∀ᵐ p ∂ν,
          p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
        rw [← (boundaryMeasure_spec e C F hboundary).2.1]
        exact ae_restrict_mem
          (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞)
            (by simp)).measurableSet
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
          T i (FiniteCircleSobolevSynthesis.circleSynthesis
            (by norm_num : (0 : ℝ) ≤ 3 / 2)
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i))),
        ae_all_iff.mpr hlocal, hpboundary] with p hsumread hlocalread hp
      rw [hsumread]
      simp only [Finset.sum_apply, hlocalread, ← Finset.sum_mul, Q.sum_eq_one hp, one_mul]
    rw [hlimit] at hsum
    exact hsum
  · intro N
    have hpboundary : ∀ᵐ p ∂ν,
        p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary M := by
      rw [← (boundaryMeasure_spec e C F hboundary).2.1]
      exact ae_restrict_mem
        (((𝓡∂ 2).transContinuousLinearEquiv e).isClosed_boundary (n := ∞)
          (by simp)).measurableSet
    have hterm : ∀ i, ((show X from T i (plateauCircleMultiplier e C P Q R scale i
        (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
          (ProductCollarH32PoissonApproximation.poissonTrunc
            (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))) : M → ℝ) =ᵐ[ν]
        surfacePlateauLocalPoisson e C P Q R (ha i) scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i := by
      intro i
      have hreturned := hT i _
        (finitePoissonBoundaryLine e C P Q R (ha i) scale
          (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i)
        (plateauCircleMultiplier_poissonTrunc_coe_ae e C P Q R
          (ha i) hscale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v) N i)
      filter_upwards [hreturned, hpboundary] with p hreturnedp hp
      exact hreturnedp.trans
        (indicator_finitePoissonBoundaryLine_eq_surface e C P Q R
          (ha i) hscale (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v)
            N i (hwindow i) hp)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦
        T i (plateauCircleMultiplier e C P Q R scale i
          (FiniteCircleSobolevSynthesis.circleSynthesis (by norm_num : (0 : ℝ) ≤ 3 / 2)
            (ProductCollarH32PoissonApproximation.poissonTrunc
              (A.localData (by norm_num : (0 : ℝ) ≤ 3 / 2) v i) N)))),
      ae_all_iff.mpr hterm] with p hsumread htermread
    rw [hsumread]
    simp only [finitePoissonScalar, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun i _ ↦ htermread i)

end SteklovLean.FullChartPoissonBoundaryReturn

section AxiomCheck

/-- info: 'SteklovLean.FullChartPoissonBoundaryReturn.exists_globalCircleReturn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonBoundaryReturn.exists_globalCircleReturn

/-- info: 'SteklovLean.FullChartPoissonBoundaryReturn.indicator_finitePoissonBoundaryLine_eq_surface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonBoundaryReturn.indicator_finitePoissonBoundaryLine_eq_surface

/-- info: 'SteklovLean.FullChartPoissonBoundaryReturn.exists_return_finitePoisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonBoundaryReturn.exists_return_finitePoisson

/-- info: 'SteklovLean.FullChartPoissonBoundaryReturn.globalCircleReturn_localData_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonBoundaryReturn.globalCircleReturn_localData_ae

/-- info: 'SteklovLean.FullChartPoissonBoundaryReturn.exists_tendsto_finitePoissonBoundarySum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPoissonBoundaryReturn.exists_tendsto_finitePoissonBoundarySum

end AxiomCheck
