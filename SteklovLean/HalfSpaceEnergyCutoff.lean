module

public import SteklovLean.HalfSpaceDifferenceNeighborhood

@[expose] public section

noncomputable section
open Set Function Manifold Filter
open scoped ContDiff Topology Manifold BigOperators
namespace SteklovLean.HalfSpaceEnergyCutoff
open HalfSpaceW22Extension HalfSpaceW22SeamClosure

/-- A compact C1 cutoff has a globally bounded squared coordinate derivative sum. -/
theorem derivative_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D := by
  have hd (i : Fin 2) : Continuous (fun x ↦ fderiv ℝ η x (coordinateAxis i)) :=
    (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hsum : Continuous (fun x ↦ ∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) := by
    simp only [Fin.sum_univ_two]
    exact ((hd 0).pow 2).add ((hd 1).pow 2)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hsum.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ tsupport η
  · exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
  · have he : η =ᶠ[𝓝 x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hz : fderiv ℝ η x = 0 := by rw [he.fderiv_eq]; simp
    simp only [hz, zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- Construct a normalized smooth energy cutoff, equal to one near the requested
compact, supported inside the chosen open region, with an actual global derivative bound. -/
theorem exists_cutoff {K U : Set CoordinatePlane} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (η : CoordinatePlane → ℝ) (D : ℝ), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ U ∧ (∀ x ∈ K, η =ᶠ[𝓝 x] fun _ ↦ 1) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ (η x)^2 ≤ 1) ∧ 0 < D ∧
      ∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D := by
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK hU hKU
  obtain ⟨η, hηone, hηzero, hηrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, CoordinatePlane) (n := ⊤) hK.isClosed hKC
  have hs : tsupport (η : CoordinatePlane → ℝ) ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hn
    exact hx (hηzero x hn)
  have hc : HasCompactSupport (η : CoordinatePlane → ℝ) :=
    hC.of_isClosed_subset (isClosed_tsupport _) hs
  have hreg : ContDiff ℝ ∞ (η : CoordinatePlane → ℝ) := η.contMDiff.contDiff
  obtain ⟨D, hD, hd⟩ := derivative_bound η (hreg.of_le (by norm_num)) hc
  refine ⟨η, D, hreg, hc, hs.trans hCU,
    (fun x hx ↦ eventually_nhdsSet_iff_forall.mp hηone x hx), ?_, hD, hd⟩
  intro x
  obtain ⟨h0, h1⟩ := hηrange x
  exact ⟨h0, h1, by nlinarith⟩

end SteklovLean.HalfSpaceEnergyCutoff

/-- info: 'SteklovLean.HalfSpaceEnergyCutoff.derivative_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyCutoff.derivative_bound

/-- info: 'SteklovLean.HalfSpaceEnergyCutoff.exists_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyCutoff.exists_cutoff
