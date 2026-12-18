module

public import SteklovLean.HalfSpaceGreenFullApproximation
public import SteklovLean.HalfSpaceLocalFluxDivergence
public import SteklovLean.L2BoundedMultiplierConvergence

@[expose] public section

/-! # Rellich estimates for genuine weak Green data

Strong convergence of all ordered weak derivatives carries the full
variable-coefficient divergence, including coefficient derivatives, to
the limit. Compact Green data supply their own smooth approximation and
both original first traces; neither is an input to the weak estimate.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators
namespace SteklovLean.HalfSpaceWeakRellich
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceLocalFluxDivergence HalfSpaceSmoothGreenWitness
open HalfSpaceWeakTraceInequality
local notation "μ" => volume.restrict upperHalfPlane

def smoothFirst (v : CoordinatePlane → ℝ) (i : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ v x (coordinateAxis i)

def smoothSecond (v : CoordinatePlane → ℝ) (i j : Fin 2) (x : CoordinatePlane) : ℝ :=
  fderiv ℝ (smoothFirst v i) x (coordinateAxis j)

variable {A : Fin 2 → Fin 2 → CoordinatePlane → ℝ}

/-- Bounded coefficients and their divergence derivatives multiply the
actual first and ordered second L² slots into an L² full source. -/
theorem divergence_memLp
    (hA : ∀ i j, MemLp (A i j) ⊤ μ)
    (hDA : ∀ i j, MemLp (withinPartial (A i j) i) ⊤ μ)
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hJ : ∀ i, MemLp (J i) 2 μ) (hH : ∀ i j, MemLp (H i j) 2 μ) :
    MemLp (divergence A J H) 2 μ := by
  have ht (i j : Fin 2) :=
    ((hA i j).fun_mul (r := 2) (hH j i)).add ((hDA i j).fun_mul (r := 2) (hJ j))
  refine MemLp.ae_eq (Eventually.of_forall (fun x ↦ ?_))
    (((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1)))
  simp only [divergence, Fin.sum_univ_two, Pi.add_apply]

/-- The full source converges in L², without imposing symmetry on the
ordered Hessian slots or discarding the coefficient derivative terms. -/
theorem tendsto_divergence
    (hA : ∀ i j, MemLp (A i j) ⊤ μ)
    (hDA : ∀ i j, MemLp (withinPartial (A i j) i) ⊤ μ)
    {Jn : ℕ → Fin 2 → CoordinatePlane → ℝ}
    {Hn : ℕ → Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {J : Fin 2 → CoordinatePlane → ℝ} {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (hJn : ∀ n i, MemLp (Jn n i) 2 μ) (hHn : ∀ n i j, MemLp (Hn n i j) 2 μ)
    (hJ : ∀ i, MemLp (J i) 2 μ) (hH : ∀ i j, MemLp (H i j) 2 μ)
    (htJ : ∀ i, Tendsto (fun n ↦ (eLpNorm (Jn n i - J i) 2 μ).toReal) atTop (𝓝 0))
    (htH : ∀ i j, Tendsto (fun n ↦ (eLpNorm (Hn n i j - H i j) 2 μ).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (eLpNorm
      (divergence A (Jn n) (Hn n) - divergence A J H) 2 μ).toReal) atTop (𝓝 0) := by
  let c : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → CoordinatePlane → ℝ :=
    Sum.elim (fun ij ↦ A ij.1 ij.2) (fun ij ↦ withinPartial (A ij.1 ij.2) ij.1)
  let s (j : Fin 2 → CoordinatePlane → ℝ) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
      (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → CoordinatePlane → ℝ :=
    Sum.elim (fun ij ↦ h ij.2 ij.1) (fun ij ↦ j ij.2)
  have hc (a) : MemLp (c a) ⊤ μ := by
    cases a with
    | inl ij => exact hA ij.1 ij.2
    | inr ij => exact hDA ij.1 ij.2
  have hn (n a) : MemLp (s (Jn n) (Hn n) a) 2 μ := by
    cases a with
    | inl ij => exact hHn n ij.2 ij.1
    | inr ij => exact hJn n ij.2
  have hl (a) : MemLp (s J H a) 2 μ := by
    cases a with
    | inl ij => exact hH ij.2 ij.1
    | inr ij => exact hJ ij.2
  have ht (a) : Tendsto (fun n ↦
      (eLpNorm (s (Jn n) (Hn n) a - s J H a) 2 μ).toReal) atTop (𝓝 0) := by
    cases a with
    | inl ij => exact htH ij.2 ij.1
    | inr ij => exact htJ ij.2
  have he (j : Fin 2 → CoordinatePlane → ℝ) (h : Fin 2 → Fin 2 → CoordinatePlane → ℝ) :
      (fun x ↦ ∑ a, c a x * s j h a x) = divergence A j h := by
    funext x
    simp only [c, s, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Sum.elim_inl, Sum.elim_inr, divergence, Fin.sum_univ_two]
    ring
  have ht' := L2BoundedMultiplierConvergence.tendsto_finsetSum μ hc hn hl ht
  simpa only [he] using ht'

/-- Any fixed smooth Rellich estimate passes to a compact genuine Green
jet with the same full source and the same boundary representatives.
The hypothesis is only the smooth estimate, never its weak conclusion. -/
theorem boundary_estimate
    (hA : ∀ i j, MemLp (A i j) ⊤ μ)
    (hDA : ∀ i j, MemLp (withinPartial (A i j) i) ⊤ μ)
    (cT cN cE cS : ℝ)
    (hsmooth : ∀ v : CoordinatePlane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      cT * (∫ t, smoothFirst v 1 (boundaryPoint t) ^ 2) ≤
        cN * (∫ t, smoothFirst v 0 (boundaryPoint t) ^ 2) +
        cE * ((∫ x, smoothFirst v 0 x ^ 2 ∂μ) + (∫ x, smoothFirst v 1 x ^ 2 ∂μ)) +
        cS * (∫ x, divergence A (smoothFirst v) (smoothSecond v) x ^ 2 ∂μ))
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) :
    cT * (∫ t, G.firstTrace 1 t ^ 2) ≤
      cN * (∫ t, G.firstTrace 0 t ^ 2) +
      cE * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
      cS * (∫ x, divergence A J H x ^ 2 ∂μ) := by
  obtain ⟨B, _hvalue, hfirst⟩ := HalfSpaceGreenFullApproximation.exists_approx G hK hz
  let Gn (n : ℕ) := smoothUpperGreenW22Data
    (B.seq_contDiff n) (B.seq_hasCompactSupport n)
  have hJn (n i) : MemLp (smoothFirst (B.seq n) i) 2 μ := (Gn n).first_memLp i
  have hHn (n i j) : MemLp (smoothSecond (B.seq n) i j) 2 μ := (Gn n).second_memLp i j
  have hD := divergence_memLp hA hDA G.first_memLp G.second_memLp
  have hDn (n) := divergence_memLp hA hDA (hJn n) (hHn n)
  have htD := tendsto_divergence hA hDA hJn hHn G.first_memLp G.second_memLp
    B.tendsto_first B.tendsto_second
  have hBn (n i) : MemLp (fun t ↦ smoothFirst (B.seq n) i (boundaryPoint t)) 2 volume :=
    (Gn n).firstTrace_memLp i
  have hB (i : Fin 2) := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ hBn n i) (G.firstTrace_memLp i)
    (by simpa only [hfirst, smoothFirst] using B.tendsto_firstTrace i)
  have hE (i : Fin 2) := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ hJn n i) (G.first_memLp i) (B.tendsto_first i)
  have hS := tendsto_integral_sq_of_tendsto_eLpNorm hDn hD htD
  apply le_of_tendsto_of_tendsto ((hB 1).const_mul cT)
    ((((hB 0).const_mul cN).add (((hE 0).add (hE 1)).const_mul cE)).add
      (hS.const_mul cS))
  exact Eventually.of_forall fun n ↦ hsmooth (B.seq n)
    (B.seq_contDiff n) (B.seq_hasCompactSupport n)

/-- The reverse smooth Rellich estimate, with the normal boundary slot on
the left, passes to the same genuine weak Green jet.  This is the direction
used to control a harmonic conormal by its tangential `H¹` trace. -/
theorem boundary_normal_estimate
    (hA : ∀ i j, MemLp (A i j) ⊤ μ)
    (hDA : ∀ i j, MemLp (withinPartial (A i j) i) ⊤ μ)
    (cN cT cE cS : ℝ)
    (hsmooth : ∀ v : CoordinatePlane → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      cN * (∫ t, smoothFirst v 0 (boundaryPoint t) ^ 2) ≤
        cT * (∫ t, smoothFirst v 1 (boundaryPoint t) ^ 2) +
        cE * ((∫ x, smoothFirst v 0 x ^ 2 ∂μ) + (∫ x, smoothFirst v 1 x ^ 2 ∂μ)) +
        cS * (∫ x, divergence A (smoothFirst v) (smoothSecond v) x ^ 2 ∂μ))
    {f : CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    {H : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (G : UpperGreenW22Data f J H) {K : Set CoordinatePlane} (hK : IsCompact K)
    (hz : ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
      f x = 0 ∧ (∀ i, J i x = 0) ∧ ∀ i j, H i j x = 0) :
    cN * (∫ t, G.firstTrace 0 t ^ 2) ≤
      cT * (∫ t, G.firstTrace 1 t ^ 2) +
      cE * ((∫ x, J 0 x ^ 2 ∂μ) + (∫ x, J 1 x ^ 2 ∂μ)) +
      cS * (∫ x, divergence A J H x ^ 2 ∂μ) := by
  obtain ⟨B, _hvalue, hfirst⟩ := HalfSpaceGreenFullApproximation.exists_approx G hK hz
  let Gn (n : ℕ) := smoothUpperGreenW22Data
    (B.seq_contDiff n) (B.seq_hasCompactSupport n)
  have hJn (n i) : MemLp (smoothFirst (B.seq n) i) 2 μ := (Gn n).first_memLp i
  have hHn (n i j) : MemLp (smoothSecond (B.seq n) i j) 2 μ := (Gn n).second_memLp i j
  have hD := divergence_memLp hA hDA G.first_memLp G.second_memLp
  have hDn (n) := divergence_memLp hA hDA (hJn n) (hHn n)
  have htD := tendsto_divergence hA hDA hJn hHn G.first_memLp G.second_memLp
    B.tendsto_first B.tendsto_second
  have hBn (n i) : MemLp (fun t ↦ smoothFirst (B.seq n) i (boundaryPoint t)) 2 volume :=
    (Gn n).firstTrace_memLp i
  have hB (i : Fin 2) := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ hBn n i) (G.firstTrace_memLp i)
    (by simpa only [hfirst, smoothFirst] using B.tendsto_firstTrace i)
  have hE (i : Fin 2) := tendsto_integral_sq_of_tendsto_eLpNorm
    (fun n ↦ hJn n i) (G.first_memLp i) (B.tendsto_first i)
  have hS := tendsto_integral_sq_of_tendsto_eLpNorm hDn hD htD
  apply le_of_tendsto_of_tendsto ((hB 0).const_mul cN)
    ((((hB 1).const_mul cT).add (((hE 0).add (hE 1)).const_mul cE)).add
      (hS.const_mul cS))
  exact Eventually.of_forall fun n ↦ hsmooth (B.seq n)
    (B.seq_contDiff n) (B.seq_hasCompactSupport n)

end SteklovLean.HalfSpaceWeakRellich

/-- info: 'SteklovLean.HalfSpaceWeakRellich.tendsto_divergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakRellich.tendsto_divergence

/-- info: 'SteklovLean.HalfSpaceWeakRellich.boundary_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakRellich.boundary_estimate

/-- info: 'SteklovLean.HalfSpaceWeakRellich.boundary_normal_estimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakRellich.boundary_normal_estimate
