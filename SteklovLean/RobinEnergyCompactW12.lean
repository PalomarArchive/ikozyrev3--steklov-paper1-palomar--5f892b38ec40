module

public import SteklovLean.RobinEnergyTestLocalL2
public import SteklovLean.WeakW12ClassicalCompletion
public import SteklovLean.WeakW12CutoffEstimates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyCompactW12
open RobinEnergySeminorm GenuineWeakW22
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b
variable [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := M) I μ b)]
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) 1 χ) (hχc : HasCompactSupport χ)

public theorem unit_weight (s : ℝ) :
    (dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) s) = dA := by
  rw [Pointwise.wt_one]
  exact withDensity_one

/-- Multiplication by the actual compact C1 scalar, in the existing classical
W12 carrier with unit weight. The original function is retained literally. -/
def cutoffTest (u : Test I dA ν) : MS.C1dT I μ b (fun _ : M ↦ 1) 0 := by
  let f := fun p ↦ χ p * fn I dA ν u p
  have hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f := hχ.mul ((regular I dA ν u).of_le (by norm_num))
  have hc : HasCompactSupport f := hχc.mul_right
  refine (show ↥(MS.C1d I μ b (fun _ : M ↦ 1) 0) from ⟨f, ContGrad.hasContGrad_of_contMDiff I hf, ?_, ?_⟩)
  · change MemLp f 2 ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0)))
    rw [unit_weight]
    exact hf.continuous.memLp_of_hasCompactSupport hc
  · rw [unit_weight]
    exact (ContGrad.continuous_dfNorm_of_contMDiff I hf).memLp_of_hasCompactSupport
      (ContGrad.hasCompactSupport_dfNorm I hc)

/-- The classical cutoff action is linear, before completion. -/
def cutoffLinear : Test I dA ν →ₗ[ℝ] MS.C1dT I μ b (fun _ : M ↦ 1) 0 where
  toFun := cutoffTest I μ b ν hχ hχc
  map_add' u v := by
    apply Subtype.ext
    funext p
    exact mul_add _ _ _
  map_smul' a u := by
    apply Subtype.ext
    funext p
    change χ p * (a * fn I dA ν u p) = a * (χ p * fn I dA ν u p)
    ring

private theorem term_mul_restrict {K : Set M} {ψ f : M → ℝ} {A : ℝ}
    (hψ : Continuous ψ) (hA : 0 ≤ A) (hb : ∀ p, ‖ψ p‖ ≤ A)
    (hs : Function.support ψ ⊆ K) (hf : MemLp f 2 dA) :
    weakLpTerm (fun p ↦ ψ p * f p) dA ≤ A * weakLpTerm f ((dA).restrict K) := by
  have h := (WeakW12CutoffEstimates.bounded_mul hA hψ.aestronglyMeasurable hb (hf.restrict K)).2
  have hm := hψ.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hs' := (Function.support_mul_subset_left ψ f).trans hs
  exact (congrArg ENNReal.toReal
    (eLpNorm_restrict_eq_of_support_subset (p := 2) hm hs')).symm.trans_le h

/-- A continuous reading of the original scalar on the cutoff support and
the Robin gradient energy control the full unweighted W12 norm of the cutoff.
The local reading is supplied geometrically by OriginalRobinEnergyLocalL2. -/
theorem exists_bound
    (L : RobinEnergyCompletion.Space I dA ν →L[ℝ] Lp ℝ 2 ((dA).restrict (tsupport χ)))
    (hL : ∀ u : Test I dA ν, L (u : RobinEnergyCompletion.Space I dA ν) =
      RobinEnergyTestLocalL2.reading I dA ν (tsupport χ) hχc u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Test I dA ν,
      ‖cutoffTest I μ b ν hχ hχc u‖ ≤ B * ‖u‖ := by
  obtain ⟨A,hA⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨D,hD⟩ := (ContGrad.hasCompactSupport_dfNorm I hχc).exists_bound_of_continuous
    (ContGrad.continuous_dfNorm_of_contMDiff I hχ)
  let a := |A|
  let d := |D|
  have ha : 0 ≤ a := abs_nonneg _
  have hd : 0 ≤ d := abs_nonneg _
  have hχb (p : M) : ‖χ p‖ ≤ a := (hA p).trans (le_abs_self _)
  have hdb (p : M) : ‖Pointwise.dfNorm I χ p‖ ≤ d := (hD p).trans (le_abs_self _)
  have hds : Function.support (Pointwise.dfNorm I χ) ⊆ tsupport χ := by
    intro p hp
    by_contra hn
    apply hp
    rw [← ContGrad.norm_grad, ContGrad.grad_eq_zero_of_notMem_tsupport I hn, norm_zero]
  refine ⟨a + (a+d)*‖L‖, by positivity, ?_⟩
  intro u
  let f := fn I dA ν u
  have hf : MemLp f 2 dA := (regular I dA ν u).continuous.memLp_of_hasCompactSupport
    (compact I dA ν u)
  have hdf : MemLp (Pointwise.dfNorm I f) 2 dA := memLp_df I dA ν u
  have hk := RobinEnergyTestLocalL2.memLp I dA ν hχc u
  have hloc : weakLpTerm f ((dA).restrict (tsupport χ)) ≤ ‖L‖ * ‖u‖ := by
    have h := L.le_opNorm (u : RobinEnergyCompletion.Space I dA ν)
    rw [hL, UniformSpace.Completion.norm_coe] at h
    change ‖hk.toLp f‖ ≤ ‖L‖ * ‖u‖ at h
    rwa [Lp.norm_toLp] at h
  have hgrad : weakLpTerm (Pointwise.dfNorm I f) dA ≤ ‖u‖ := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp
    change (eLpNorm (Pointwise.dfNorm I f) 2 dA).toReal ^ 2 ≤ ‖u‖^2
    rw [MS.eLpNorm_toReal_sq hdf, RobinEnergySeminorm.norm_sq]
    simp only [ContGrad.norm_grad]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ ↦ sq_nonneg _))
  have hv := term_mul_restrict I μ b hχ.continuous ha hχb (subset_tsupport χ) hf
  have hj := term_mul_restrict I μ b (ContGrad.continuous_dfNorm_of_contMDiff I hχ)
    hd hdb hds hf
  have hg := WeakW12CutoffEstimates.bounded_mul ha hχ.continuous.aestronglyMeasurable hχb hdf
  have hjm := WeakW12CutoffEstimates.bounded_mul hd
    (ContGrad.continuous_dfNorm_of_contMDiff I hχ).aestronglyMeasurable hdb hf
  have hb := InvariantWeakW22.weakLpTerm_le_add_of_pointwise hg.1.norm hjm.1.norm
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (fun p ↦ Pointwise.dfNorm_nonneg I (fun p ↦ χ p * f p) p) (fun p ↦ by
      have h := Cutoff.dfNorm_mul_le I (hχ.mdifferentiable (by simp) p)
        ((regular I dA ν u).mdifferentiable (by norm_num) p)
      simpa only [f, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (Pointwise.dfNorm_nonneg I (fn I dA ν u) p),
        abs_of_nonneg (Pointwise.dfNorm_nonneg I χ p), mul_comm (|fn I dA ν u p|)] using h)
    (ContGrad.continuous_dfNorm_of_contMDiff I
      (hχ.mul ((regular I dA ν u).of_le (by norm_num)))).aestronglyMeasurable
  simp only [weakLpTerm, eLpNorm_norm _ hg.1.aestronglyMeasurable,
    eLpNorm_norm _ hjm.1.aestronglyMeasurable] at hb
  have hsqrt : ‖cutoffTest I μ b ν hχ hχc u‖ ≤
      weakLpTerm (fun p ↦ χ p * f p) dA +
        weakLpTerm (Pointwise.dfNorm I (fun p ↦ χ p * f p)) dA := by
    have hm (s : ℝ) : (SteklovLean.riemannianMeasure (M := M) I μ b).withDensity
        (Pointwise.wt (fun _ : M ↦ 1) s) = dA := unit_weight I μ b s
    rw [MS.norm_C1dT, MS.w12Norm]
    simp only [MS.aTerm, MS.bTerm, MS.mu0, MS.mu1, hm]
    change Real.sqrt (weakLpTerm (fun p ↦ χ p * f p) dA * weakLpTerm (fun p ↦ χ p * f p) dA +
      weakLpTerm (Pointwise.dfNorm I (fun p ↦ χ p * f p)) dA *
        weakLpTerm (Pointwise.dfNorm I (fun p ↦ χ p * f p)) dA) ≤ _
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (weakLpTerm_nonneg _ _) (weakLpTerm_nonneg _ _), ?_⟩
    have hn := mul_nonneg (weakLpTerm_nonneg (fun p ↦ χ p * f p) dA)
      (weakLpTerm_nonneg (Pointwise.dfNorm I (fun p ↦ χ p * f p)) dA)
    nlinarith only [hn]
  have hval := hv.trans (mul_le_mul_of_nonneg_left hloc ha)
  have hfirst := hb.trans (add_le_add
    (hg.2.trans (mul_le_mul_of_nonneg_left hgrad ha))
    (hj.trans (mul_le_mul_of_nonneg_left hloc hd)))
  apply hsqrt.trans
  dsimp only [f, weakLpTerm] at hval hfirst ⊢
  nlinarith only [hval,hfirst]

/-- The same literal cutoff action extends to the Robin completion with
values in the already constructed complete full weak W12 space. -/
theorem exists_map
    (L : RobinEnergyCompletion.Space I dA ν →L[ℝ] Lp ℝ 2 ((dA).restrict (tsupport χ)))
    (hL : ∀ u : Test I dA ν, L (u : RobinEnergyCompletion.Space I dA ν) =
      RobinEnergyTestLocalL2.reading I dA ν (tsupport χ) hχc u) :
    ∃ R : RobinEnergyCompletion.Space I dA ν →L[ℝ] WeakW12.Space I μ b (fun _ : M ↦ 1) 0,
      ∀ u : Test I dA ν, R (u : RobinEnergyCompletion.Space I dA ν) =
        WeakW12Classical.toWeak I μ b (cutoffTest I μ b ν hχ hχc u) := by
  obtain ⟨B,_,hB⟩ := exists_bound I μ b ν hχ hχc L hL
  let T := (WeakW12Classical.toWeak I μ b).toContinuousLinearMap.comp
    ((cutoffLinear I μ b ν hχ hχc).mkContinuous B hB)
  letI := WeakW12.completeSpace I μ b (rho := fun _ : M ↦ 1) (δ := 0)
    continuous_const (fun _ ↦ zero_lt_one)
  exact ⟨T.fromCompletion, fun u ↦ ContinuousLinearMap.fromCompletion_apply_coe T u⟩

end SteklovLean.RobinEnergyCompactW12

/-- info: 'SteklovLean.RobinEnergyCompactW12.cutoffTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompactW12.cutoffTest

/-- info: 'SteklovLean.RobinEnergyCompactW12.cutoffLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompactW12.cutoffLinear

/-- info: 'SteklovLean.RobinEnergyCompactW12.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompactW12.exists_bound

/-- info: 'SteklovLean.RobinEnergyCompactW12.exists_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyCompactW12.exists_map
