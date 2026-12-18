module

/-
Scratch file (round 4): the FINITE-SUM ASSEMBLY of Meyers-Serrin on a manifold.

The local half (chart reading -> Euclidean Meyers-Serrin -> push back) is taken as a
HYPOTHESIS `hlocal`, in exactly the shape the chart route delivers it.  What is proved here is
the gluing: the partition identity turns `f` into a finite sum of pieces, the pieces are
approximated one by one, and the approximants are added up.
-/
public import SteklovLean.PartGlue

@[expose] public section

open MeasureTheory Set Filter Bundle
open scoped Topology ENNReal Manifold ContDiff

noncomputable section

namespace SteklovLean.SumStep

open SteklovLean SteklovLean.Pointwise SteklovLean.MS SteklovLean.ContGrad

/-! ## 1. The partition decomposition (`(1)` of the task) -/

section Decomp

variable {M : Type*} [TopologicalSpace M]

/-- **`f` is the finite sum of its partition pieces.**  Only the identity `∑ φ_j = 1` ON
`tsupport f` is needed: off the support both sides vanish, because every piece `φ_j * f`
vanishes there too. -/
theorem sub_finset_sum {κ : Type*} {chi : κ → M → ℝ} {f : M → ℝ} (J : Finset κ)
    (hJ : ∀ x ∈ tsupport f, ∑ j ∈ J, chi j x = 1) :
    f = ∑ j ∈ J, fun x ↦ chi j x * f x := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ tsupport f
  · rw [← Finset.sum_mul, hJ x hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- a `Finset` sum of compactly supported functions is compactly supported -/
theorem hasCompactSupport_finset_sum {κ : Type*} {g : κ → M → ℝ}
    (hg : ∀ j, HasCompactSupport (g j)) (J : Finset κ) :
    HasCompactSupport (∑ j ∈ J, g j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact HasCompactSupport.zero
  | insert a s ha IH =>
      rw [Finset.sum_insert ha]
      exact (hg a).add IH

end Decomp

/-! ## 2. The `Finset` triangle inequality in `ℝ≥0∞` (`(2)` of the task)

Everything is stated in `ℝ≥0∞`; no `toReal` appears, since `ENNReal.toReal ⊤ = 0` would let an
INFINITE norm satisfy the bound. -/

section Lp

variable {M : Type*} [MeasurableSpace M]

/-- **the core estimate.**  `J.card` copies of a bound `ofReal η` add up to `ofReal (card * η)`;
the hypothesis `card * η < ε` is what makes the conclusion STRICT, and it is harmless at
`J = ∅`, where the left side is `0`. -/
theorem eLpNorm_finset_sum_lt {κ : Type*} {ν : Measure M} {J : Finset κ} {G : κ → M → ℝ}
    (hmeas : ∀ j ∈ J, AEStronglyMeasurable (G j) ν)
    {η ε : ℝ} (hb : ∀ j ∈ J, eLpNorm (G j) 2 ν ≤ ENNReal.ofReal η)
    (hcard : (J.card : ℝ) * η < ε) (hε : 0 < ε) :
    eLpNorm (∑ j ∈ J, G j) 2 ν < ENNReal.ofReal ε := by
  calc eLpNorm (∑ j ∈ J, G j) 2 ν
      ≤ ∑ j ∈ J, eLpNorm (G j) 2 ν := eLpNorm_sum_le one_le_two
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal η := Finset.sum_le_sum hb
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((J.card : ℝ) * η) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hcard

/-- **(2), the `j = 0` shape.**  If the `j`-th approximant is within `ofReal η` of the `j`-th
partition piece, the sum of the approximants is within `ofReal ε` of `f`. -/
theorem eLpNorm_sub_finset_sum_le {κ : Type*} {ν : Measure M} {J : Finset κ}
    {f : M → ℝ} {chi : κ → M → ℝ} {g : κ → M → ℝ}
    (hdec : f = ∑ j ∈ J, fun x ↦ chi j x * f x)
    (hmeas : ∀ j ∈ J, AEStronglyMeasurable (g j - fun x ↦ chi j x * f x) ν)
    {η ε : ℝ}
    (hb : ∀ j ∈ J, eLpNorm (g j - fun x ↦ chi j x * f x) 2 ν ≤ ENNReal.ofReal η)
    (hcard : (J.card : ℝ) * η < ε) (hε : 0 < ε) :
    eLpNorm ((∑ j ∈ J, g j) - f) 2 ν < ENNReal.ofReal ε := by
  have key : (∑ j ∈ J, g j) - f = ∑ j ∈ J, (g j - fun x ↦ chi j x * f x) := by
    rw [Finset.sum_sub_distrib, ← hdec]
  rw [key]
  exact eLpNorm_finset_sum_lt hmeas hb hcard hε

/-- **(2), the `j = 1` shape.**  The gradient term is not additive, so it is handled by a
POINTWISE domination by the sum instead. -/
theorem eLpNorm_lt_of_le_finset_sum {κ : Type*} {ν : Measure M} {J : Finset κ}
    {F : M → ℝ} {G : κ → M → ℝ}
    (hF : AEStronglyMeasurable F ν)
    (hle : ∀ x, ‖F x‖ ≤ (∑ j ∈ J, G j) x)
    (hmeas : ∀ j ∈ J, AEStronglyMeasurable (G j) ν)
    {η ε : ℝ} (hb : ∀ j ∈ J, eLpNorm (G j) 2 ν ≤ ENNReal.ofReal η)
    (hcard : (J.card : ℝ) * η < ε) (hε : 0 < ε) :
    eLpNorm F 2 ν < ENNReal.ofReal ε :=
  lt_of_le_of_lt (eLpNorm_mono_real hF hle) (eLpNorm_finset_sum_lt hmeas hb hcard hε)

end Lp

/-! ## 3. The manifold side: smoothness and the pointwise gradient bound -/

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (rho : M → ℝ) (δ : ℝ)

set_option linter.unusedSectionVars false in
/-- `MDifferentiable` is stable under a `Finset` sum.  Mathlib's `MDifferentiable.sum` is stated
for an index in `Type 0` only, and the index here is the manifold itself. -/
theorem mdifferentiable_finset_sum {κ : Type*} {h : κ → M → ℝ}
    (hd : ∀ j, MDifferentiable I 𝓘(ℝ, ℝ) (h j)) (J : Finset κ) :
    MDifferentiable I 𝓘(ℝ, ℝ) (∑ j ∈ J, h j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      have hz : (∑ j ∈ (∅ : Finset κ), h j) = fun _ : M ↦ (0 : ℝ) := by
        funext y; simp
      rw [hz]
      exact mdifferentiable_const
  | insert a s ha IH =>
      rw [Finset.sum_insert ha]
      exact (hd a).add IH

set_option linter.unusedSectionVars false in
theorem dfNorm_zero_fun : dfNorm I (0 : M → ℝ) = fun _ ↦ 0 := dfNorm_const I 0

set_option linter.unusedSectionVars false in
/-- **Subadditivity of the pointwise gradient norm over a `Finset` sum.**  This is what
`PartGlue.w12Norm_finset_sum_le` does NOT give: that lemma is about the integrated seminorm of a
carrier element, whereas the gluing needs the POINTWISE bound before integrating. -/
theorem dfNorm_finset_sum_le {κ : Type*} {h : κ → M → ℝ}
    (hd : ∀ j, MDifferentiable I 𝓘(ℝ, ℝ) (h j)) (J : Finset κ) (x : M) :
    dfNorm I (∑ j ∈ J, h j) x ≤ ∑ j ∈ J, dfNorm I (h j) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [dfNorm_zero_fun I]
  | insert a s ha IH =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (dfNorm_add_le I (hd a x) (mdifferentiable_finset_sum I hd s x)) ?_
      exact add_le_add le_rfl IH

set_option linter.unusedSectionVars false in
/-- **(3) of the task.**  A `Finset` sum of `C^n` functions is `C^n`. -/
theorem contMDiff_finset_sum {κ : Type*} {n : WithTop ℕ∞} {g : κ → M → ℝ}
    (hg : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) n (g j)) (J : Finset κ) :
    ContMDiff I 𝓘(ℝ, ℝ) n (∑ j ∈ J, g j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      have hz : (∑ j ∈ (∅ : Finset κ), g j) = fun _ : M ↦ (0 : ℝ) := by
        funext y; simp
      rw [hz]
      exact contMDiff_const
  | insert a s ha IH =>
      rw [Finset.sum_insert ha]
      exact (hg a).add IH

set_option linter.unusedSectionVars false in
/-- **(3), packaged**: a `Finset` sum of smooth compactly supported functions is smooth and
compactly supported. -/
theorem sum_smooth_isSmooth {κ : Type*} {n : WithTop ℕ∞} {g : κ → M → ℝ}
    (hg : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) n (g j)) (hgc : ∀ j, HasCompactSupport (g j))
    (J : Finset κ) :
    ContMDiff I 𝓘(ℝ, ℝ) n (∑ j ∈ J, g j) ∧ HasCompactSupport (∑ j ∈ J, g j) :=
  ⟨contMDiff_finset_sum I hg J, hasCompactSupport_finset_sum hgc J⟩

/-! ## 4. The assembly -/

set_option linter.unusedSectionVars false in
/-- **THE FINITE-SUM ASSEMBLY.**  Given
* a compactly supported `C¹` function `f` with continuous gradient,
* a finite family `chi j` of smooth functions summing to `1` on `tsupport f`,
* and, for every `j` and every tolerance `η > 0`, a smooth compactly supported `g` approximating
  the piece `chi j * f` to within `η` in BOTH Sobolev terms (`hlocal` — exactly what the chart
  route delivers),

there is ONE smooth compactly supported function approximating `f` to within `ε` in both terms.

All four `eLpNorm`s are in `ℝ≥0∞`: no `toReal` anywhere, so an infinite norm cannot satisfy a
bound. -/
theorem exists_smooth_approx_of_local {κ : Type*} {chi : κ → M → ℝ} (J : Finset κ)
    {f : M → ℝ} (hf : HasContGrad I f)
    (hchi : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi j))
    (hJ : ∀ x ∈ tsupport f, ∑ j ∈ J, chi j x = 1)
    (hlocal : ∀ (j : κ) (η : ℝ), 0 < η → ∃ g : M → ℝ,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
        eLpNorm (g - fun x ↦ chi j x * f x) 2 (mu0 I μ b rho δ) < ENNReal.ofReal η ∧
        eLpNorm (dfNorm I (g - fun x ↦ chi j x * f x)) 2 (mu1 I μ b rho δ)
          < ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - f) 2 (mu0 I μ b rho δ) < ENNReal.ofReal ε ∧
      eLpNorm (dfNorm I (g - f)) 2 (mu1 I μ b rho δ) < ENNReal.ofReal ε := by
  classical
  -- the per-piece tolerance
  obtain ⟨η, hη, hcard⟩ : ∃ η : ℝ, 0 < η ∧ (J.card : ℝ) * η < ε := by
    refine ⟨ε / (2 * ((J.card : ℝ) + 1)), by positivity, ?_⟩
    have hn : (0 : ℝ) ≤ (J.card : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) < 2 * ((J.card : ℝ) + 1) := by positivity
    have h1 : (J.card : ℝ) / (2 * ((J.card : ℝ) + 1)) < 1 := by
      rw [div_lt_one hd]; linarith
    calc (J.card : ℝ) * (ε / (2 * ((J.card : ℝ) + 1)))
        = ((J.card : ℝ) / (2 * ((J.card : ℝ) + 1))) * ε := by ring
      _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
      _ = ε := one_mul ε
  -- the family of local approximants
  choose g hgsm hgcs hg0 hg1 using fun j ↦ hlocal j η hη
  -- the decomposition of `f`
  have hdec : f = ∑ j ∈ J, fun x ↦ chi j x * f x := sub_finset_sum J hJ
  -- regularity bookkeeping
  have hchi1 : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) 1 (chi j) := fun j ↦
    (hchi j).of_le (by exact_mod_cast le_top)
  have hgsm1 : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) 1 (g j) := fun j ↦
    (hgsm j).of_le (by exact_mod_cast le_top)
  have hcgP : ∀ j, HasContGrad I (fun x ↦ chi j x * f x) := fun j ↦
    HasContGrad.mul I (hasContGrad_of_contMDiff I (hchi1 j)) hf
  have hcgG : ∀ j, HasContGrad I (g j) := fun j ↦ hasContGrad_of_contMDiff I (hgsm1 j)
  have hcgD : ∀ j, HasContGrad I (g j - fun x ↦ chi j x * f x) := by
    intro j
    have h := HasContGrad.add I (hcgG j) (HasContGrad.neg I (hcgP j))
    rwa [← sub_eq_add_neg] at h
  have hmeas0 : ∀ j ∈ J,
      AEStronglyMeasurable (g j - fun x ↦ chi j x * f x) (mu0 I μ b rho δ) :=
    fun j _ ↦ (hcgD j).1.continuous.aestronglyMeasurable
  have hmeas1 : ∀ j ∈ J,
      AEStronglyMeasurable (dfNorm I (g j - fun x ↦ chi j x * f x)) (mu1 I μ b rho δ) :=
    fun j _ ↦ ((hcgD j).continuous_dfNorm I).aestronglyMeasurable
  refine ⟨∑ j ∈ J, g j, contMDiff_finset_sum I hgsm J, hasCompactSupport_finset_sum hgcs J,
    eLpNorm_sub_finset_sum_le hdec hmeas0 (fun j _ ↦ (hg0 j).le) hcard hε, ?_⟩
  -- the gradient term: pointwise domination, then the same `Finset` estimate
  have key : (∑ j ∈ J, g j) - f = ∑ j ∈ J, (g j - fun x ↦ chi j x * f x) := by
    rw [Finset.sum_sub_distrib, ← hdec]
  have hptw : ∀ x, ‖dfNorm I ((∑ j ∈ J, g j) - f) x‖
      ≤ (∑ j ∈ J, dfNorm I (g j - fun x ↦ chi j x * f x)) x := by
    intro x
    rw [key, Real.norm_of_nonneg (dfNorm_nonneg I _ x), Finset.sum_apply]
    exact dfNorm_finset_sum_le I (fun j ↦ (hcgD j).1) J x
  have hG := hasContGrad_of_contMDiff I (contMDiff_finset_sum I hgsm1 J)
  have hD : HasContGrad I ((∑ j ∈ J, g j) - f) := hG.add I (HasContGrad.neg I hf)
  exact eLpNorm_lt_of_le_finset_sum (hD.measurable_dfNorm I).aestronglyMeasurable hptw hmeas1 (fun j _ ↦ (hg1 j).le) hcard hε

/-! ## 5. Two certificates -/

set_option linter.unusedSectionVars false in
/-- **No-vacuity certificate against the `toReal` trap.**  The conclusions above are strict
bounds by `ENNReal.ofReal ε`, which is `< ⊤`; so each of them genuinely forces the `ℝ≥0∞` norm to
be FINITE.  Had the statement read `(eLpNorm …).toReal < ε`, an infinite norm would have
satisfied it, since `ENNReal.toReal ⊤ = 0`. -/
theorem eLpNorm_ne_top_of_lt_ofReal {ν : Measure M} {F : M → ℝ} {ε : ℝ}
    (h : eLpNorm F 2 ν < ENNReal.ofReal ε) : eLpNorm F 2 ν ≠ ⊤ :=
  (h.trans ENNReal.ofReal_lt_top).ne

set_option linter.unusedSectionVars false in
/-- **Non-vacuity of the local hypothesis.**  `hlocal` is satisfiable: for `f = 0` every piece is
`0` and `g = 0` meets both bounds.  So `exists_smooth_approx_of_local` is not quantifying over an
empty hypothesis set. -/
theorem hlocal_zero {κ : Type*} (chi : κ → M → ℝ) :
    ∀ (j : κ) (η : ℝ), 0 < η → ∃ g : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - fun x ↦ chi j x * (0 : M → ℝ) x) 2 (mu0 I μ b rho δ) < ENNReal.ofReal η ∧
      eLpNorm (dfNorm I (g - fun x ↦ chi j x * (0 : M → ℝ) x)) 2 (mu1 I μ b rho δ)
        < ENNReal.ofReal η := by
  intro j η hη
  have hz : ((0 : M → ℝ) - fun x ↦ chi j x * (0 : M → ℝ) x) = (fun _ : M ↦ (0 : ℝ)) := by
    funext x; simp
  refine ⟨0, contMDiff_const, HasCompactSupport.zero, ?_, ?_⟩
  · rw [hz, show eLpNorm (fun _ : M ↦ (0 : ℝ)) 2 (mu0 I μ b rho δ) = 0 from by simp]
    exact ENNReal.ofReal_pos.mpr hη
  · rw [hz, dfNorm_const I 0,
      show eLpNorm (fun _ : M ↦ (0 : ℝ)) 2 (mu1 I μ b rho δ) = 0 from by simp]
    exact ENNReal.ofReal_pos.mpr hη

set_option linter.unusedSectionVars false in
/-- **`hlocal` for a function that is already smooth.**  Each piece `chi j * f` is then itself
smooth and compactly supported, so it approximates itself with error `0`. -/
theorem hlocal_of_smooth {κ : Type*} {chi : κ → M → ℝ}
    (hchi : ∀ j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (chi j))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∀ (j : κ) (η : ℝ), 0 < η → ∃ g : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - fun x ↦ chi j x * f x) 2 (mu0 I μ b rho δ) < ENNReal.ofReal η ∧
      eLpNorm (dfNorm I (g - fun x ↦ chi j x * f x)) 2 (mu1 I μ b rho δ)
        < ENNReal.ofReal η := by
  intro j η hη
  have hz : ((fun x ↦ chi j x * f x) - fun x ↦ chi j x * f x) = (fun _ : M ↦ (0 : ℝ)) := by
    funext x; simp
  refine ⟨fun x ↦ chi j x * f x, (hchi j).mul hf, HasCompactSupport.mul_left hfc, ?_, ?_⟩
  · rw [hz, show eLpNorm (fun _ : M ↦ (0 : ℝ)) 2 (mu0 I μ b rho δ) = 0 from by simp]
    exact ENNReal.ofReal_pos.mpr hη
  · rw [hz, dfNorm_const I 0,
      show eLpNorm (fun _ : M ↦ (0 : ℝ)) 2 (mu1 I μ b rho δ) = 0 from by simp]
    exact ENNReal.ofReal_pos.mpr hη

set_option linter.unusedSectionVars false in
/-- **End-to-end non-vacuity of the assembly.**  Feeding `exists_smooth_approx_of_local` with a
one-element partition — a smooth cutoff equal to `1` on the support of `f`, from
`PartGlue.exists_smooth_cutoff_one_on_compact` — recovers the (trivial but non-vacuous) case of an
`f` that is already smooth.  The point is that the whole interface really composes: `hJ`,
`hlocal` and the conclusion all typecheck against genuine inhabitants, with `f` arbitrary and in
particular NON-zero. -/
theorem exists_smooth_approx_of_smooth [T2Space M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ HasCompactSupport g ∧
      eLpNorm (g - f) 2 (mu0 I μ b rho δ) < ENNReal.ofReal ε ∧
      eLpNorm (dfNorm I (g - f)) 2 (mu1 I μ b rho δ) < ENNReal.ofReal ε := by
  classical
  obtain ⟨psi, hpsim, -, hpsi1⟩ :=
    SteklovLean.PartGlue.exists_smooth_cutoff_one_on_compact I hfc
  refine exists_smooth_approx_of_local I μ b rho δ ({()} : Finset Unit)
    (chi := fun _ : Unit ↦ psi)
    (hasContGrad_of_contMDiff I (hf.of_le (by exact_mod_cast le_top)))
    (fun _ ↦ hpsim) ?_ (hlocal_of_smooth I μ b rho δ (fun _ ↦ hpsim) hf hfc) hε
  intro x hx
  rw [Finset.sum_singleton]
  exact hpsi1 x hx

end Manifold

end SteklovLean.SumStep

section AxiomCheck
open SteklovLean.SumStep
/-- info: 'SteklovLean.SumStep.sub_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.sub_finset_sum
/-- info: 'SteklovLean.SumStep.hasCompactSupport_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.hasCompactSupport_finset_sum
/-- info: 'SteklovLean.SumStep.eLpNorm_finset_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.eLpNorm_finset_sum_lt
/-- info: 'SteklovLean.SumStep.eLpNorm_sub_finset_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.eLpNorm_sub_finset_sum_le
/-- info: 'SteklovLean.SumStep.eLpNorm_lt_of_le_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.eLpNorm_lt_of_le_finset_sum
/-- info: 'SteklovLean.SumStep.mdifferentiable_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.mdifferentiable_finset_sum
/-- info: 'SteklovLean.SumStep.dfNorm_finset_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.dfNorm_finset_sum_le
/-- info: 'SteklovLean.SumStep.contMDiff_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.contMDiff_finset_sum
/-- info: 'SteklovLean.SumStep.sum_smooth_isSmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.sum_smooth_isSmooth
/-- info: 'SteklovLean.SumStep.exists_smooth_approx_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.exists_smooth_approx_of_local
/-- info: 'SteklovLean.SumStep.eLpNorm_ne_top_of_lt_ofReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.eLpNorm_ne_top_of_lt_ofReal
/-- info: 'SteklovLean.SumStep.hlocal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.hlocal_zero
/-- info: 'SteklovLean.SumStep.hlocal_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.hlocal_of_smooth
/-- info: 'SteklovLean.SumStep.exists_smooth_approx_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.SumStep.exists_smooth_approx_of_smooth
#check @SteklovLean.SumStep.exists_smooth_approx_of_smooth
#check @SteklovLean.SumStep.sub_finset_sum
#check @SteklovLean.SumStep.eLpNorm_sub_finset_sum_le
#check @SteklovLean.SumStep.exists_smooth_approx_of_local
end AxiomCheck
