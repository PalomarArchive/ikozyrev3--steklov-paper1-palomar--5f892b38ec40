module

public import SteklovLean.WeakW12Carrier

@[expose] public section

/-! # The exact quadratic seminorm of the full first-order weak graph

Both terms use the original weighted scalar and intrinsic covector energies.
No second derivative or smooth approximation is required. The resulting
seminorm obeys the parallelogram law; completeness is a separate obligation.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.WeakW12Quadratic
open WeakW12Carrier GenuineWeakW22 InvariantWeakW22 InvariantWeakNormComparison

private theorem sqrt_two_sq_triangle (a b c : Fin 2 → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hab : ∀ i, c i ≤ a i + b i) :
    Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  let A : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 a
  let B : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 b
  have hn := norm_add_le A B
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at hn
  have hm : (∑ i, c i ^ 2) ≤ ∑ i, (a i + b i) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ sq_le_sq₀ (hc i) ((hc i).trans (hab i)) |>.mpr (hab i)
  exact (Real.sqrt_le_sqrt hm).trans hn

private theorem slot_parallelogram {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f g p m : Y → ℝ) (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hp : MemLp p 2 ν) (hm : MemLp m 2 ν)
    (h : ∀ y, p y ^ 2 + m y ^ 2 = 2 * (f y ^ 2 + g y ^ 2)) :
    weakLpTerm p ν ^ 2 + weakLpTerm m ν ^ 2 =
      2 * (weakLpTerm f ν ^ 2 + weakLpTerm g ν ^ 2) := by
  have hi {q : Y → ℝ} (hq : MemLp q 2 ν) : Integrable (fun y ↦ q y ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  rw [weakLpTerm_sq_eq_integral_sq ν p hp, weakLpTerm_sq_eq_integral_sq ν m hm,
    weakLpTerm_sq_eq_integral_sq ν f hf, weakLpTerm_sq_eq_integral_sq ν g hg,
    ← integral_add (hi hp) (hi hm), ← integral_add (hi hf) (hi hg), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall h)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E)

variable {rho : M → ℝ} {δ : ℝ}

/-- The original two weighted L² energies, combined quadratically. -/
def energyNorm (u : Carrier I μ b rho δ) : ℝ :=
  Real.sqrt (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
    weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2)

/-- Squaring recovers exactly the two original weighted energies. -/
theorem energyNorm_sq (u : Carrier I μ b rho δ) :
    energyNorm I μ b u ^ 2 =
      weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
      weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The two-slot quadratic energy satisfies the triangle inequality. -/
theorem energyNorm_add_le (u v : Carrier I μ b rho δ) :
    energyNorm I μ b (u + v) ≤ energyNorm I μ b u + energyNorm I μ b v := by
  let slots (w : Carrier I μ b rho δ) : Fin 2 → ℝ :=
    ![weakLpTerm (raw I μ b w).1 (MS.mu0 I μ b rho δ),
      weakLpTerm (fun p ↦ ‖(raw I μ b w).2 p‖) (MS.mu1 I μ b rho δ)]
  have hn w i : 0 ≤ slots w i := by
    fin_cases i <;> exact weakLpTerm_nonneg _ _
  have ht i : slots (u + v) i ≤ slots u i + slots v i := by
    fin_cases i
    · exact weakLpTerm_add_le (data I μ b u).value_mem (data I μ b v).value_mem
    · exact weakLpTerm_le_add_of_pointwise (data I μ b u).gradient_mem
        (data I μ b v).gradient_mem (fun p ↦ norm_nonneg ((raw I μ b u).2 p))
        (fun p ↦ norm_nonneg ((raw I μ b v).2 p))
        (fun p ↦ norm_nonneg ((raw I μ b (u + v)).2 p))
        (fun p ↦ norm_add_le ((raw I μ b u).2 p) ((raw I μ b v).2 p))
        (data I μ b (u + v)).gradient_mem.aestronglyMeasurable
  have he (w : Carrier I μ b rho δ) :
      Real.sqrt (∑ i, slots w i ^ 2) = energyNorm I μ b w := by
    simp only [slots, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, energyNorm]
  simpa only [he] using sqrt_two_sq_triangle (slots u) (slots v) (slots (u + v)) (hn _) ht

/-- Absolute homogeneity uses the actual intrinsic dual norm. -/
theorem energyNorm_smul (a : ℝ) (u : Carrier I μ b rho δ) :
    energyNorm I μ b (a • u) = |a| * energyNorm I μ b u := by
  have he : (fun p ↦ ‖(raw I μ b (a • u)).2 p‖) =
      |a| • (fun p ↦ ‖(raw I μ b u).2 p‖) := by
    funext p
    exact MS.dual_norm_smul I p a ((raw I μ b u).2 p)
  unfold energyNorm
  rw [he]
  change Real.sqrt (weakLpTerm (a • (raw I μ b u).1) _ ^ 2 +
    weakLpTerm (|a| • (fun p ↦ ‖(raw I μ b u).2 p‖)) _ ^ 2) = _
  rw [weakLpTerm_smul, weakLpTerm_smul, abs_abs]
  rw [show (|a| * weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ)) ^ 2 +
      (|a| * weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ)) ^ 2 =
      |a| ^ 2 * (weakLpTerm (raw I μ b u).1 (MS.mu0 I μ b rho δ) ^ 2 +
        weakLpTerm (fun p ↦ ‖(raw I μ b u).2 p‖) (MS.mu1 I μ b rho δ) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg a)]

/-- The exact first-order energy defines a real seminorm. -/
def energySeminorm : Seminorm ℝ (Carrier I μ b rho δ) where
  toFun := energyNorm I μ b
  map_zero' := by
    have he : (fun p ↦ ‖(raw I μ b (0 : Carrier I μ b rho δ)).2 p‖) = (0 : M → ℝ) :=
      funext fun p ↦ (norm_zero (E := TangentSpace I p →L[ℝ] ℝ))
    unfold energyNorm
    rw [he]
    simp only [raw_zero, Prod.fst_zero, weakLpTerm, eLpNorm_zero,
      ENNReal.toReal_zero, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_zero]
  add_le' := energyNorm_add_le I μ b
  neg' u := by simpa using energyNorm_smul I μ b (-1) u
  smul' a u := by simpa only [Real.norm_eq_abs] using energyNorm_smul I μ b a u

instance : SeminormedAddCommGroup (Carrier I μ b rho δ) :=
  (energySeminorm I μ b).toAddGroupSeminorm.toSeminormedAddCommGroup
instance : NormedSpace ℝ (Carrier I μ b rho δ) :=
  { (inferInstance : Module ℝ (Carrier I μ b rho δ)) with
    norm_smul_le a u := (map_smul_eq_mul (energySeminorm I μ b) a u).le }

/-- The installed norm is precisely the original quadratic energy. -/
theorem norm_eq_energyNorm (u : Carrier I μ b rho δ) : ‖u‖ = energyNorm I μ b u := rfl

/-- The full first-order graph obeys the parallelogram identity. -/
theorem energyNorm_parallelogram (u v : Carrier I μ b rho δ) :
    energyNorm I μ b (u + v) ^ 2 + energyNorm I μ b (u - v) ^ 2 =
      2 * (energyNorm I μ b u ^ 2 + energyNorm I μ b v ^ 2) := by
  let r (w : Carrier I μ b rho δ) := raw I μ b w
  have h0 := slot_parallelogram (MS.mu0 I μ b rho δ) (r u).1 (r v).1
    (r (u + v)).1 (r (u - v)).1
    (data I μ b u).value_mem (data I μ b v).value_mem
    (data I μ b (u + v)).value_mem (data I μ b (u - v)).value_mem
    (fun p ↦ by change ((r u).1 p + (r v).1 p) ^ 2 + ((r u).1 p - (r v).1 p) ^ 2 = _; ring)
  have h1 := slot_parallelogram (MS.mu1 I μ b rho δ)
    (fun p ↦ ‖(r u).2 p‖) (fun p ↦ ‖(r v).2 p‖)
    (fun p ↦ ‖(r (u + v)).2 p‖) (fun p ↦ ‖(r (u - v)).2 p‖)
    (data I μ b u).gradient_mem (data I μ b v).gradient_mem
    (data I μ b (u + v)).gradient_mem (data I μ b (u - v)).gradient_mem
    (fun p ↦ by
      change ‖(r u).2 p + (r v).2 p‖ ^ 2 + ‖(r u).2 p - (r v).2 p‖ ^ 2 = _
      simpa only [pow_two] using MS.dual_parallelogram I p ((r u).2 p) ((r v).2 p))
  simp only [energyNorm_sq]
  dsimp only [r] at h0 h1
  linarith

end SteklovLean.WeakW12Quadratic

/-- info: 'SteklovLean.WeakW12Quadratic.energyNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energyNorm

/-- info: 'SteklovLean.WeakW12Quadratic.energyNorm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energyNorm_sq

/-- info: 'SteklovLean.WeakW12Quadratic.energyNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energyNorm_add_le

/-- info: 'SteklovLean.WeakW12Quadratic.energyNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energyNorm_smul

/-- info: 'SteklovLean.WeakW12Quadratic.energySeminorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energySeminorm

/-- info: 'SteklovLean.WeakW12Quadratic.norm_eq_energyNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.norm_eq_energyNorm

/-- info: 'SteklovLean.WeakW12Quadratic.energyNorm_parallelogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.WeakW12Quadratic.energyNorm_parallelogram
