module

public import SteklovLean.ImmersionFluxDifferenceBound
public import SteklovLean.L2CoefficientFreezing

@[expose] public section

/-! # Uniform freezing of the geometric flux matrix on a small chart patch -/

noncomputable section

open Bundle Manifold MeasureTheory Set Module Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.ImmersionFluxFreezing

open ImmersionCoordinates ImmersionFluxDerivatives

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  (F : C2Immersion (M := M) I) (b : Basis (Fin 2) ℝ E) (c : M)

/-- All four geometric flux coefficients share one positive Lipschitz constant on a convex
compact subset of the physical chart. -/
theorem exists_uniform_lipschitz_on_convex_compact {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) :
    ∃ L : ℝ, 0 < L ∧ ∀ i j : Fin 2, ∀ x ∈ K, ∀ y ∈ K,
      ‖fluxCoeff F b c i j ((extChartAt I c).symm y) -
        fluxCoeff F b c i j ((extChartAt I c).symm x)‖ ≤ L * ‖y - x‖ := by
  obtain ⟨L00, hL00, hb00⟩ :=
    ImmersionFluxDifferenceBound.on_convex_compact F b c hK hconv hKU 0 0
  obtain ⟨L01, hL01, hb01⟩ :=
    ImmersionFluxDifferenceBound.on_convex_compact F b c hK hconv hKU 0 1
  obtain ⟨L10, hL10, hb10⟩ :=
    ImmersionFluxDifferenceBound.on_convex_compact F b c hK hconv hKU 1 0
  obtain ⟨L11, hL11, hb11⟩ :=
    ImmersionFluxDifferenceBound.on_convex_compact F b c hK hconv hKU 1 1
  let L := L00 + L01 + L10 + L11
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro i j x hx y hy
  have hnorm : 0 ≤ ‖y - x‖ := norm_nonneg _
  fin_cases i <;> fin_cases j
  · exact (hb00 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb01 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb10 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)
  · exact (hb11 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hnorm)

/-- On a patch of radius `r` about the freezing centre, every coefficient oscillates by at most
`L*r`. The alternative outside the patch matches the support-aware L2 multiplier interface. -/
theorem exists_supported_oscillation_bound {K : Set E}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (z : E) (hz : z ∈ K)
    (r : ℝ) (hKr : ∀ x ∈ K, ‖x - z‖ ≤ r)
    (μ : Measure E) (second : Fin 2 → Fin 2 → Lp ℝ 2 μ)
    (hzero : ∀ i j, ∀ᵐ x ∂μ, x ∉ K → second i j x = 0) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧ ∀ i j, ∀ᵐ x ∂μ,
      second i j x = 0 ∨
        ‖fluxCoeff F b c i j ((extChartAt I c).symm x) -
          fluxCoeff F b c i j ((extChartAt I c).symm z)‖ ≤ L * r := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_lipschitz_on_convex_compact F b c hK hconv hKU
  have hr : 0 ≤ r := by
    have := hKr z hz
    simpa using this
  refine ⟨L, hL, mul_nonneg hL.le hr, ?_⟩
  intro i j
  filter_upwards [hzero i j] with x hx
  by_cases hxK : x ∈ K
  · right
    exact (hLip i j z hz x hxK).trans
      (mul_le_mul_of_nonneg_left (hKr x hxK) hL.le)
  · exact Or.inl (hx hxK)

/-- The support-aware oscillation estimate survives the linear change of variables used to
identify an arbitrary interior chart with the standard Euclidean plane.  This is the form
consumed by `FullChartInteriorH2Rellich`: its second-derivative slots are supported in `T '' K`,
whereas the geometric flux coefficients are still evaluated in the original chart. -/
theorem exists_supported_oscillation_bound_image
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hKU : K ⊆ ClosableManifold.chartU I c) (z : E) (hz : z ∈ K)
    (r : ℝ) (hKr : ∀ x ∈ K, ‖x - z‖ ≤ r)
    (T : E ≃L[ℝ] P) (ν : Measure P)
    (second : Fin 2 → Fin 2 → Lp ℝ 2 ν)
    (hzero : ∀ i j, ∀ᵐ y ∂ν, y ∉ T '' K → second i j y = 0) :
    ∃ L : ℝ, 0 < L ∧ 0 ≤ L * r ∧ ∀ i j, ∀ᵐ y ∂ν,
      second i j y = 0 ∨
        ‖fluxCoeff F b c i j ((extChartAt I c).symm (T.symm y)) -
          fluxCoeff F b c i j ((extChartAt I c).symm z)‖ ≤ L * r := by
  obtain ⟨L, hL, hLip⟩ := exists_uniform_lipschitz_on_convex_compact F b c hK hconv hKU
  have hr : 0 ≤ r := by
    have := hKr z hz
    simpa using this
  refine ⟨L, hL, mul_nonneg hL.le hr, ?_⟩
  intro i j
  filter_upwards [hzero i j] with y hy
  by_cases hyK : y ∈ T '' K
  · rcases hyK with ⟨x, hxK, rfl⟩
    right
    simpa using (hLip i j z hz x hxK).trans
      (mul_le_mul_of_nonneg_left (hKr x hxK) hL.le)
  · exact Or.inl (hy hyK)

/-- A positive patch radius can always be chosen so that the Lipschitz oscillation meets the
half-smallness threshold of the absorption lemma. -/
theorem exists_absorption_radius (C L : ℝ) (hC : 0 ≤ C) (hL : 0 < L) :
    ∃ r : ℝ, 0 < r ∧ C * (L * r) ≤ 1 / 2 := by
  let r := (2 * (C + 1) * L)⁻¹
  have hden : 0 < 2 * (C + 1) * L := by positivity
  refine ⟨r, inv_pos.mpr hden, ?_⟩
  dsimp only [r]
  rw [← mul_assoc, ← div_eq_mul_inv]
  rw [div_le_iff₀ hden]
  nlinarith [hL]

end SteklovLean.ImmersionFluxFreezing

section AxiomCheck

/-- info: 'SteklovLean.ImmersionFluxFreezing.exists_uniform_lipschitz_on_convex_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxFreezing.exists_uniform_lipschitz_on_convex_compact

/-- info: 'SteklovLean.ImmersionFluxFreezing.exists_supported_oscillation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxFreezing.exists_supported_oscillation_bound

/-- info: 'SteklovLean.ImmersionFluxFreezing.exists_supported_oscillation_bound_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxFreezing.exists_supported_oscillation_bound_image

/-- info: 'SteklovLean.ImmersionFluxFreezing.exists_absorption_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ImmersionFluxFreezing.exists_absorption_radius

end AxiomCheck
