module

public import SteklovLean.RobinEnergyCompletion
public import SteklovLean.WeakW12Classical

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology
namespace SteklovLean.RobinEnergyW12Approximation
open RobinEnergySeminorm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)
  (ν : Measure M) [IsFiniteMeasureOnCompacts ν]
local notation "dA" => Pointwise.riemannianMeasure (M := M) I μ b
variable [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := M) I μ b)]

public theorem unit_weight (s : ℝ) :
    (dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) s) = dA := by
  rw [Pointwise.wt_one]
  exact withDensity_one

/-- The SAME compact C2 scalar as an unweighted classical W12 element. -/
def classical : Test I dA ν →ₗ[ℝ] MS.C1dT I μ b (fun _ : M ↦ 1) 0 where
  toFun u := by
    have hf := (regular I dA ν u).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    refine (show ↥(MS.C1d I μ b (fun _ : M ↦ 1) 0) from
      ⟨fn I dA ν u,ContGrad.hasContGrad_of_contMDiff I hf,?_,?_⟩)
    · change MemLp (fn I dA ν u) 2 ((dA).withDensity (Pointwise.wt (fun _ : M ↦ 1) (2*0)))
      rw [unit_weight]
      exact hf.continuous.memLp_of_hasCompactSupport (compact I dA ν u)
    · rw [unit_weight]
      exact memLp_df I dA ν u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The actual weak W12 reading of the same test. No boundedness in the
opposite direction from Robin energy to global W12 is asserted. -/
def weakTest : Test I dA ν →ₗ[ℝ] WeakW12.Space I μ b (fun _ : M ↦ 1) 0 :=
  (WeakW12Classical.toWeak I μ b).toLinearMap.comp (classical I μ b ν)

/-- A physical continuous W12 trace bounds the stronger test Robin norm by
the W12 norm. The trace equality is discharged by the geometric trace theorem. -/
theorem exists_bound
    (T : WeakW12.Space I μ b (fun _ : M ↦ 1) 0 →L[ℝ] Lp ℝ 2 ν)
    (hT : ∀ u : Test I dA ν, T (weakTest I μ b ν u) = trace I dA ν u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Test I dA ν, ‖u‖ ≤ C * ‖weakTest I μ b ν u‖ := by
  refine ⟨Real.sqrt (1 + ‖T‖^2), Real.sqrt_nonneg _, ?_⟩
  intro u
  let f := fn I dA ν u
  have hv : MemLp f 2 dA := (regular I dA ν u).continuous.memLp_of_hasCompactSupport (compact I dA ν u)
  have hd : MemLp (Pointwise.dfNorm I f) 2 dA := memLp_df I dA ν u
  have hw : ‖weakTest I μ b ν u‖ = ‖classical I μ b ν u‖ :=
    (WeakW12Classical.toWeak I μ b).norm_map _
  have hclass := MS.norm_C1dT_sq I μ b (fun _ : M ↦ 1) 0 (classical I μ b ν u)
  have hm (s : ℝ) : (SteklovLean.riemannianMeasure (M := M) I μ b).withDensity
      (Pointwise.wt (fun _ : M ↦ 1) s) = dA := unit_weight I μ b s
  simp only [MS.aTerm, MS.bTerm, MS.mu0, MS.mu1, hm] at hclass
  change ‖classical I μ b ν u‖ * ‖classical I μ b ν u‖ =
    (eLpNorm f 2 dA).toReal^2 + (eLpNorm (Pointwise.dfNorm I f) 2 dA).toReal^2 at hclass
  rw [MS.eLpNorm_toReal_sq hv, MS.eLpNorm_toReal_sq hd] at hclass
  have htrace : ‖trace I dA ν u‖ ≤ ‖T‖ * ‖weakTest I μ b ν u‖ := by
    rw [← hT]
    exact T.le_opNorm _
  have htraceSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htrace
  have ht : ‖trace I dA ν u‖^2 = ∫ p, f p^2 ∂ν := by
    change ‖(memLp_trace I dA ν u).toLp f‖^2 = _
    rw [Lp.norm_toLp]
    exact MS.eLpNorm_toReal_sq (memLp_trace I dA ν u)
  rw [ht] at htraceSq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq]
  simp only [ContGrad.norm_grad]
  rw [hw] at htraceSq ⊢
  have hp : 0 ≤ ∫ p, f p^2 ∂dA := integral_nonneg fun _ ↦ sq_nonneg _
  dsimp only [f] at hclass htraceSq hp
  nlinarith only [hclass,htraceSq,hp]

/-- Every actual test approximation converging in full W12 also converges
in Robin energy. Both physical trace and the norm bound pass to the SAME limit. -/
theorem exists_limit
    (T : WeakW12.Space I μ b (fun _ : M ↦ 1) 0 →L[ℝ] Lp ℝ 2 ν)
    (hT : ∀ u : Test I dA ν, T (weakTest I μ b ν u) = trace I dA ν u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℕ → Test I dA ν)
      (f : WeakW12.Space I μ b (fun _ : M ↦ 1) 0),
      Tendsto (fun n ↦ weakTest I μ b ν (u n)) atTop (𝓝 f) →
      ∃ w : RobinEnergyCompletion.Space I dA ν,
        Tendsto (fun n ↦ (u n : RobinEnergyCompletion.Space I dA ν)) atTop (𝓝 w) ∧
        RobinEnergyCompletion.boundary I dA ν w = T f ∧ ‖w‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hC,hnorm⟩ := exists_bound I μ b ν T hT
  refine ⟨C,hC,?_⟩
  intro u f hf
  let s := fun n ↦ (u n : RobinEnergyCompletion.Space I dA ν)
  have hdist (n m : ℕ) : dist (s n) (s m) ≤
      C * dist (weakTest I μ b ν (u n)) (weakTest I μ b ν (u m)) := by
    simp only [s,dist_eq_norm]
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    simpa only [map_sub] using hnorm (u n-u m)
  obtain ⟨d,hd,hdb,hdlim⟩ := cauchySeq_iff_le_tendsto_0.mp hf.cauchySeq
  have hsc : CauchySeq s := cauchySeq_iff_le_tendsto_0.mpr
    ⟨fun n ↦ C*d n,fun n ↦ mul_nonneg hC (hd n),
      fun n m N hn hm ↦ (hdist n m).trans (mul_le_mul_of_nonneg_left (hdb n m N hn hm) hC),
      by simpa only [mul_zero] using tendsto_const_nhds.mul hdlim⟩
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hsc
  refine ⟨w,hw,?_,?_⟩
  · have hb := (RobinEnergyCompletion.boundary I dA ν).continuous.tendsto w |>.comp hw
    have ht := T.continuous.tendsto f |>.comp hf
    have he : (fun n ↦ RobinEnergyCompletion.boundary I dA ν (s n)) =
        fun n ↦ T (weakTest I μ b ν (u n)) := by
      funext n
      exact (RobinEnergyCompletion.boundary_coe I dA ν (u n)).trans (hT (u n)).symm
    exact tendsto_nhds_unique (hb.congr (fun n ↦ congrFun he n)) ht
  · exact le_of_tendsto_of_tendsto hw.norm (tendsto_const_nhds.mul hf.norm)
      (Eventually.of_forall fun n ↦ by
        simpa only [s,UniformSpace.Completion.norm_coe] using hnorm (u n))

end SteklovLean.RobinEnergyW12Approximation

/-- info: 'SteklovLean.RobinEnergyW12Approximation.classical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyW12Approximation.classical

/-- info: 'SteklovLean.RobinEnergyW12Approximation.weakTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyW12Approximation.weakTest

/-- info: 'SteklovLean.RobinEnergyW12Approximation.exists_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyW12Approximation.exists_bound

/-- info: 'SteklovLean.RobinEnergyW12Approximation.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RobinEnergyW12Approximation.exists_limit
