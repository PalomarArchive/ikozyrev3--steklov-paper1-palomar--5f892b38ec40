module

public import SteklovLean.FullChartBoundaryParameter
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-!
# Compact localization of the actual metric conormal coefficients

A compact subset of the actual physical boundary parameter domain determines
a common smooth cutoff. Multiplication by this cutoff gives globally C¹,
compactly supported, Lipschitz functions on the line, equal to the actual
metric coefficients near the chosen compact set. All constants precede the
input scalar or trace. Circle periodization remains a separate operation.
-/

noncomputable section

open Bundle Manifold Set Module Filter Function
open scoped ContDiff Manifold Topology NNReal

namespace SteklovLean.FullChartBoundaryConormalLocalization

open FullChartBoundaryParameter ImmersionCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : M)

/-- The physical parameter domain supplies one smooth cutoff for any
compact subset, with support still strictly inside the valid chart domain. -/
theorem exists_boundary_cutoff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSV : S ⊆ parameterDomain e z c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ parameterDomain e z c ∧
      (∀ᶠ t in 𝓝ˢ S, ψ t = 1) ∧ ∀ t, ψ t ∈ Icc 0 1 := by
  obtain ⟨K, hK, hSK, hKV⟩ :=
    exists_compact_between hS (isOpen_parameterDomain e z c hz) hSV
  obtain ⟨ψ, hψone, hψzero, hψrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ) (n := ⊤) hS.isClosed hSK
  have hψK : tsupport (ψ : ℝ → ℝ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro t ht
    by_contra hnot
    exact ht (hψzero t hnot)
  exact ⟨ψ, ψ.contMDiff.contDiff, hK.of_isClosed_subset (isClosed_tsupport _) hψK,
    hψK.trans hKV, hψone, hψrange⟩

variable [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 1 M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M]
  (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- Literal multiplication of the actual physical coefficient by the boundary cutoff. -/
def localizedCoeff (ψ : ℝ → ℝ) (i : Fin 2) (t : ℝ) : ℝ :=
  ψ t * lineCoeff e z c F i t

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M] in
theorem localizedCoeff_eq_of_cutoff_one (ψ : ℝ → ℝ) (i : Fin 2) {t : ℝ}
    (ht : ψ t = 1) : localizedCoeff e z c F ψ i t = lineCoeff e z c F i t := by
  simp only [localizedCoeff, ht, one_mul]

omit [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) 2 M] in
theorem localizedCoeff_hasCompactSupport (ψ : ℝ → ℝ)
    (hψ : HasCompactSupport ψ) (i : Fin 2) :
    HasCompactSupport (localizedCoeff e z c F ψ i) := hψ.mul_right

/-- The cutoff eliminates all invalid inverse-chart values, including
their neighbourhoods; C¹ regularity therefore holds on the whole line. -/
theorem contDiff_localizedCoeff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψV : tsupport ψ ⊆ parameterDomain e z c) (i : Fin 2) :
    ContDiff ℝ 1 (localizedCoeff e z c F ψ i) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t ∈ parameterDomain e z c
  · exact hψ.contDiffAt.mul (contDiffAt_lineCoeff e z c F hz ht i)
  · have hs : t ∉ tsupport ψ := fun h ↦ ht (hψV h)
    have he : ψ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hs
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with u hu
    simp only [localizedCoeff, hu, Pi.zero_apply, zero_mul]

theorem exists_lipschitzWith_localizedCoeff
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ parameterDomain e z c) (i : Fin 2) :
    ∃ L : ℝ≥0, LipschitzWith L (localizedCoeff e z c F ψ i) :=
  ContDiff.lipschitzWith_of_hasCompactSupport
    (localizedCoeff_hasCompactSupport e z c F ψ hψc i)
    (contDiff_localizedCoeff e z c F hz ψ hψ hψV i) (by decide)

/-- Geometry selects a single cutoff and common global bounds for both
actual conormal coefficients. They agree with the uncut coefficients in
a neighbourhood of the prescribed compact part of the physical boundary. -/
theorem exists_localized_conormal_coefficients
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    {S : Set ℝ} (hS : IsCompact S) (hSV : S ⊆ parameterDomain e z c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ parameterDomain e z c ∧ (∀ᶠ t in 𝓝ˢ S, ψ t = 1) ∧
      ∃ L : ℝ≥0, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 2,
        ContDiff ℝ 1 (localizedCoeff e z c F ψ i) ∧
        HasCompactSupport (localizedCoeff e z c F ψ i) ∧
        LipschitzWith L (localizedCoeff e z c F ψ i) ∧
        ∀ t, ‖localizedCoeff e z c F ψ i t‖ ≤ B := by
  obtain ⟨ψ, hψ, hψc, hψV, hψone, -⟩ := exists_boundary_cutoff e z c hz hS hSV
  have hc (i : Fin 2) := contDiff_localizedCoeff e z c F hz ψ
    (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hψV i
  have hcomp (i : Fin 2) := localizedCoeff_hasCompactSupport e z c F ψ hψc i
  obtain ⟨L0, hL0⟩ := exists_lipschitzWith_localizedCoeff e z c F hz ψ
    (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hψc hψV 0
  obtain ⟨L1, hL1⟩ := exists_lipschitzWith_localizedCoeff e z c F hz ψ
    (hψ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hψc hψV 1
  obtain ⟨B0, hB0⟩ := (hcomp 0).exists_bound_of_continuous (hc 0).continuous
  obtain ⟨B1, hB1⟩ := (hcomp 1).exists_bound_of_continuous (hc 1).continuous
  refine ⟨ψ, hψ, hψc, hψV, hψone, max L0 L1, max 0 (max B0 B1), le_max_left _ _, ?_⟩
  intro i
  refine ⟨hc i, hcomp i, ?_, ?_⟩
  · fin_cases i
    · exact hL0.weaken (le_max_left _ _)
    · exact hL1.weaken (le_max_right _ _)
  · intro t
    fin_cases i
    · exact (hB0 t).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB1 t).trans ((le_max_right _ _).trans (le_max_right _ _))

end SteklovLean.FullChartBoundaryConormalLocalization

section AxiomCheck

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.exists_boundary_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.exists_boundary_cutoff

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff_eq_of_cutoff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff_eq_of_cutoff_one

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.localizedCoeff_hasCompactSupport

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.contDiff_localizedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.contDiff_localizedCoeff

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.exists_lipschitzWith_localizedCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.exists_lipschitzWith_localizedCoeff

/-- info: 'SteklovLean.FullChartBoundaryConormalLocalization.exists_localized_conormal_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartBoundaryConormalLocalization.exists_localized_conormal_coefficients

end AxiomCheck
