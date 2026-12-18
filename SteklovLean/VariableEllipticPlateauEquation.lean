module

public import SteklovLean.VariableEllipticWeakDivergence
public import SteklovLean.WeakLocalMultiplier
public import SteklovLean.WeakC1GradientTests

@[expose] public section

/-!
# Transfer a variable elliptic equation across a plateau

If two gradient representatives agree on the domain containing the support
of every test function, their divergence equations agree there.  The result
also supplies the integrability witnesses required by the cutoff-source API.
This is the order-independent form of the equation transfer previously
proved for the hand-written third-order cutoff jet.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace SteklovLean.VariableEllipticPlateauEquation

open WeakDeriv VariableEllipticWeakDivergence

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A global smooth-test divergence equation transfers to any gradient that
agrees with the old one on the local test domain. -/
theorem equation_on_of_eqOn
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (ρ : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hP : ∀ j, MemLp (P j) 2 μ) (hρ : MemLp ρ 2 μ)
    (hPG : ∀ x ∈ U, ∀ j, P j x = G j x)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ) =
        ∫ x, φ x * ρ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a P i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ := by
  intro φ hφ hφc hφU
  have hφLp : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφ (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have hflux (i : Fin 2) : MemLp (flux a P i) 2 μ :=
    flux_memLp a P hac has hP i
  have hterm (i : Fin 2) : Integrable
      (fun x ↦ flux a P i x * fderiv ℝ φ x (w i)) μ :=
    (hflux i).integrable_mul (hdφ i)
  have hleft : Integrable
      (fun x ↦ ∑ i, flux a P i x * fderiv ℝ φ x (w i)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have hright : Integrable (fun x ↦ ρ x * φ x) μ :=
    hρ.integrable_mul hφLp
  refine ⟨hleft, hright, ?_⟩
  have hpoint (i : Fin 2) (x : E) :
      flux a P i x * fderiv ℝ φ x (w i) =
        flux a G i x * fderiv ℝ φ x (w i) := by
    by_cases hx : x ∈ U
    · congr 1
      simp only [flux]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hPG x hx j]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hx (hφU hmem)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      simp only [hd, zero_apply, mul_zero]
  have htermG (i : Fin 2) : Integrable
      (fun x ↦ flux a G i x * fderiv ℝ φ x (w i)) μ :=
    (hterm i).congr (Filter.Eventually.of_forall fun x ↦ hpoint i x)
  calc
    (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦
        Finset.sum_congr rfl fun i _ ↦ hpoint i x
    _ = ∑ i : Fin 2, ∫ x,
          fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ htermG i)]
      apply Finset.sum_congr rfl
      intro i _hi
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
    _ = ∫ x, φ x * ρ x ∂μ := hequation φ hφ hφc
    _ = ∫ x, ρ x * φ x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _

/-- A local divergence equation also transfers across an almost-everywhere
gradient identification on its test domain.  This is the representative
invariance needed for Sobolev Hessians, whose mixed entries need not have
been chosen pointwise symmetrically. -/
theorem equation_on_of_aeEqOn
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (ρ : E → ℝ)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (has : ∀ i j, ContDiff ℝ ∞ (a i j))
    (hP : ∀ j, MemLp (P j) 2 μ) (hρ : MemLp ρ 2 μ)
    (hPG : ∀ᵐ x ∂μ, x ∈ U → ∀ j, P j x = G j x)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ) =
        ∫ x, φ x * ρ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a P i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ := by
  intro φ hφ hφc hφU
  have hφLp : MemLp φ 2 μ :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφ (i : Fin 2) :
      MemLp (fun x ↦ fderiv ℝ φ x (w i)) 2 μ :=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) (w i))
  have hflux (i : Fin 2) : MemLp (flux a P i) 2 μ :=
    flux_memLp a P hac has hP i
  have hterm (i : Fin 2) : Integrable
      (fun x ↦ flux a P i x * fderiv ℝ φ x (w i)) μ :=
    (hflux i).integrable_mul (hdφ i)
  have hleft : Integrable
      (fun x ↦ ∑ i, flux a P i x * fderiv ℝ φ x (w i)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have hright : Integrable (fun x ↦ ρ x * φ x) μ :=
    hρ.integrable_mul hφLp
  refine ⟨hleft, hright, ?_⟩
  have hpoint : ∀ᵐ x ∂μ, ∀ i,
      flux a P i x * fderiv ℝ φ x (w i) =
        flux a G i x * fderiv ℝ φ x (w i) := by
    filter_upwards [hPG] with x hx
    intro i
    by_cases hxU : x ∈ U
    · congr 1
      simp only [flux]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hx hxU j]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hxU (hφU hmem)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      simp only [hd, zero_apply, mul_zero]
  have htermG (i : Fin 2) : Integrable
      (fun x ↦ flux a G i x * fderiv ℝ φ x (w i)) μ :=
    (hterm i).congr (hpoint.mono fun _ hx ↦ hx i)
  calc
    (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ := by
      apply integral_congr_ae
      exact hpoint.mono fun _ hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i
    _ = ∑ i : Fin 2, ∫ x,
          fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ htermG i)]
      apply Finset.sum_congr rfl
      intro i _hi
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
    _ = ∫ x, φ x * ρ x ∂μ := hequation φ hφ hφc hφU
    _ = ∫ x, ρ x * φ x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _

/-- Compact-local version of `equation_on_of_aeEqOn`.  Coefficients need
only be continuous on the test domain and the source only `L²` on compact
subsets of that domain.  This is the representative-transfer interface used
after locally differentiating a geometric equation at the boundary seam. -/
theorem equation_on_of_aeEqOn_locallyL2
    {U : Set E} (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (ρ : E → ℝ)
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (hP : ∀ j, MemLp (P j) 2 μ)
    (hρ : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp ρ 2 (μ.restrict K))
    (hPG : ∀ᵐ x ∂μ, x ∈ U → ∀ j, P j x = G j x)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ) =
        ∫ x, φ x * ρ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a P i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ := by
  intro φ hφ hφc hφU
  have hflux (i : Fin 2) :
      MemLp (flux a P i) 2 (μ.restrict (tsupport φ)) := by
    have hmul (j : Fin 2) :=
      WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
        ((hP j).restrict (tsupport φ)) hφc ((ha i j).mono hφU)
    have hs := (hmul 0).add (hmul 1)
    convert hs using 1
    ext x
    simp only [flux, Fin.sum_univ_two, Pi.add_apply]
  have hterm (i : Fin 2) : Integrable
      (fun x ↦ flux a P i x * fderiv ℝ φ x (w i)) μ :=
    integrable_mul_fderiv_test_of_memLp_restrict (w i)
      (hflux i) hφ hφc Subset.rfl
  have hleft : Integrable
      (fun x ↦ ∑ i, flux a P i x * fderiv ℝ φ x (w i)) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  have hright : Integrable (fun x ↦ ρ x * φ x) μ :=
    integrable_mul_test_of_memLp_restrict
      (hρ (tsupport φ) hφc hφU) hφ.continuous hφc Subset.rfl
  refine ⟨hleft, hright, ?_⟩
  have hpoint : ∀ᵐ x ∂μ, ∀ i,
      flux a P i x * fderiv ℝ φ x (w i) =
        flux a G i x * fderiv ℝ φ x (w i) := by
    filter_upwards [hPG] with x hx
    intro i
    by_cases hxU : x ∈ U
    · congr 1
      simp only [flux]
      apply Finset.sum_congr rfl
      intro j _
      rw [hx hxU j]
    · have hxt : x ∉ tsupport φ := fun hmem ↦ hxU (hφU hmem)
      have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxt
      simp only [hd, zero_apply, mul_zero]
  have htermG (i : Fin 2) : Integrable
      (fun x ↦ flux a G i x * fderiv ℝ φ x (w i)) μ :=
    (hterm i).congr (hpoint.mono fun _ hx ↦ hx i)
  calc
    (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ∑ i, flux a G i x * fderiv ℝ φ x (w i) ∂μ := by
      apply integral_congr_ae
      exact hpoint.mono fun _ hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i
    _ = ∑ i : Fin 2, ∫ x,
        fderiv ℝ φ x (w i) * flux a G i x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ ↦ htermG i)]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _
    _ = ∫ x, φ x * ρ x ∂μ := hequation φ hφ hφc hφU
    _ = ∫ x, ρ x * φ x ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ mul_comm _ _

/-- The compact-local a.e. transfer remains valid for every compact `C¹`
test.  Smooth transfer is followed by the common-support density theorem for
an inhomogeneous locally `L²` divergence identity. -/
theorem equation_on_of_aeEqOn_locallyL2_contDiff_one
    {U : Set E} (hU : IsOpen U) (w : Fin 2 → E)
    (a : Fin 2 → Fin 2 → E → ℝ)
    (G P : Fin 2 → E → ℝ) (ρ : E → ℝ)
    (ha : ∀ i j, ContinuousOn (a i j) U)
    (hP : ∀ j, MemLp (P j) 2 μ)
    (hρ : ∀ K : Set E, IsCompact K → K ⊆ U →
      MemLp ρ 2 (μ.restrict K))
    (hPG : ∀ᵐ x ∂μ, x ∈ U → ∀ j, P j x = G j x)
    (hequation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ∫ x, fderiv ℝ φ x (w i) * flux a G i x ∂μ) =
        ∫ x, φ x * ρ x ∂μ) :
    ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      Integrable (fun x ↦ ∑ i,
        flux a P i x * fderiv ℝ φ x (w i)) μ ∧
      Integrable (fun x ↦ ρ x * φ x) μ ∧
      (∫ x, ∑ i, flux a P i x * fderiv ℝ φ x (w i) ∂μ) =
        ∫ x, ρ x * φ x ∂μ := by
  have hsmooth := equation_on_of_aeEqOn_locallyL2
    w a G P ρ ha hP hρ hPG hequation
  have hflux (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U)
      (i : Fin 2) : MemLp (flux a P i) 2 (μ.restrict K) := by
    have hmul (j : Fin 2) :=
      WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact
        ((hP j).restrict K) hK ((ha i j).mono hKU)
    have hs := (hmul 0).add (hmul 1)
    convert hs using 1
    ext x
    simp only [flux, Fin.sum_univ_two, Pi.add_apply]
  apply WeakC1GradientTests.divergence_identity hU hflux hρ
  intro ψ hψ hψc hψU
  exact (hsmooth ψ hψ hψc hψU).2.2

end SteklovLean.VariableEllipticPlateauEquation

/-- info: 'SteklovLean.VariableEllipticPlateauEquation.equation_on_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticPlateauEquation.equation_on_of_eqOn

/-- info: 'SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn

/-- info: 'SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2

/-- info: 'SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.VariableEllipticPlateauEquation.equation_on_of_aeEqOn_locallyL2_contDiff_one
