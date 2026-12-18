module

public import SteklovLean.HalfSpaceW22SeamClosure

@[expose] public section

/-!
# Pointwise bound for a fixed smooth multiplier on a full two-dimensional jet

This is the finite-dimensional Leibniz estimate needed after inserting a subordinate boundary
plateau.  It controls the value, both first readings, and all four ordered second readings of a
product by the corresponding seven readings of the varying scalar.  The constant depends only on
uniform bounds for the fixed multiplier's own two-jet.
-/

noncomputable section

open scoped BigOperators

namespace SteklovLean.FullChartPlateauJetMultiplier

open HalfSpaceW22Extension HalfSpaceW22SeamClosure

/-- A scalar value together with its two first and four ordered second coordinate readings. -/
@[ext] structure PlaneScalarJet where
  value : ℝ
  first : Fin 2 → ℝ
  second : Fin 2 → Fin 2 → ℝ

/-- The complete ordered two-jet Leibniz formula. -/
def productJet (a u : PlaneScalarJet) : PlaneScalarJet where
  value := a.value * u.value
  first i := a.value * u.first i + a.first i * u.value
  second i j := a.value * u.second i j + a.first j * u.first i +
    a.first i * u.first j + a.second i j * u.value

/-- Sum of squares of all seven scalar jet readings. -/
def energy (u : PlaneScalarJet) : ℝ :=
  u.value ^ 2 + ∑ i, u.first i ^ 2 + ∑ i, ∑ j, u.second i j ^ 2

/-- The classical ordered coordinate two-jet of a scalar on the full plane. -/
def classicalJet (f : CoordinatePlane → ℝ) (x : CoordinatePlane) : PlaneScalarJet where
  value := f x
  first i := fderiv ℝ f x (coordinateAxis i)
  second i j := fderiv ℝ (fun y ↦ fderiv ℝ f y (coordinateAxis i)) x (coordinateAxis j)

/-- The complete classical jet energy varies continuously for every C2 scalar. -/
theorem continuous_energy_classicalJet {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ energy (classicalJet f x)) := by
  have hfirst (i : Fin 2) : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x (coordinateAxis i)) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  unfold energy classicalJet
  exact ((hf.continuous.pow 2).add
    (continuous_finsetSum _ fun i _ ↦ (hfirst i).continuous.pow 2)).add
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (((hfirst i).continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)

theorem value_sq_le_energy (u : PlaneScalarJet) : u.value ^ 2 ≤ energy u := by
  simp only [energy, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u.first 0), sq_nonneg (u.first 1),
    sq_nonneg (u.second 0 0), sq_nonneg (u.second 0 1),
    sq_nonneg (u.second 1 0), sq_nonneg (u.second 1 1)]

theorem first_sq_le_energy (u : PlaneScalarJet) (i : Fin 2) :
    u.first i ^ 2 ≤ energy u := by
  have hi : u.first i ^ 2 ≤ ∑ k : Fin 2, u.first k ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (u.first k)) (Finset.mem_univ i)
  have hv : 0 ≤ u.value ^ 2 := sq_nonneg _
  have hs : 0 ≤ ∑ k : Fin 2, ∑ l : Fin 2, u.second k l ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold energy
  linarith

theorem second_sq_le_energy (u : PlaneScalarJet) (i j : Fin 2) :
    u.second i j ^ 2 ≤ energy u := by
  have hij : u.second i j ^ 2 ≤ ∑ l : Fin 2, u.second i l ^ 2 :=
    Finset.single_le_sum (fun l _ ↦ sq_nonneg (u.second i l)) (Finset.mem_univ j)
  have hi : (∑ l : Fin 2, u.second i l ^ 2) ≤
      ∑ k : Fin 2, ∑ l : Fin 2, u.second k l ^ 2 :=
    Finset.single_le_sum
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg (u.second k l))
      (Finset.mem_univ i)
  have hv : 0 ≤ u.value ^ 2 := sq_nonneg _
  have hf : 0 ≤ ∑ k : Fin 2, u.first k ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg (u.first k)
  unfold energy
  linarith

/-- Compactness produces a single bound for the value, both first readings, and all four ordered
second readings of a fixed C2 multiplier. -/
theorem exists_uniform_classicalJet_bound {K : Set CoordinatePlane} (hK : IsCompact K)
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      |(classicalJet f x).value| ≤ C ∧
      (∀ i, |(classicalJet f x).first i| ≤ C) ∧
      ∀ i j, |(classicalJet f x).second i j| ≤ C := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (continuous_energy_classicalJet hf).continuousOn
  let C := max 1 D
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have he : energy (classicalJet f x) ≤ C :=
    (le_trans (le_abs_self _) (hD x hx)).trans (le_max_right _ _)
  have habs {z : ℝ} (hz : z ^ 2 ≤ energy (classicalJet f x)) : |z| ≤ C := by
    have hzC : z ^ 2 ≤ C := hz.trans he
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - C)]
  exact ⟨habs (value_sq_le_energy _), fun i ↦ habs (first_sq_le_energy _ i),
    fun i j ↦ habs (second_sq_le_energy _ i j)⟩

/-- The abstract product jet is exactly the classical two-jet of a product. -/
theorem classicalJet_mul {f g : CoordinatePlane → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : CoordinatePlane) :
    classicalJet (fun y ↦ f y * g y) x = productJet (classicalJet f x) (classicalJet g x) := by
  ext i j
  · rfl
  · simp only [classicalJet, productJet]
    rw [fderiv_fun_mul (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt]
    simp only [add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [classicalJet, productJet]
    have hfi : ContDiff ℝ 1 (fun y ↦ fderiv ℝ f y (coordinateAxis i)) :=
      (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hgi : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y (coordinateAxis i)) :=
      (hg.fderiv_right (by norm_num)).clm_apply contDiff_const
    have hfirst : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (coordinateAxis i)) =
        fun y ↦ f y * fderiv ℝ g y (coordinateAxis i) +
          fderiv ℝ f y (coordinateAxis i) * g y := by
      funext y
      rw [fderiv_fun_mul (hf.differentiable (by norm_num)).differentiableAt
        (hg.differentiable (by norm_num)).differentiableAt]
      simp only [add_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfirst]
    rw [fderiv_fun_add
      (((hf.of_le (by norm_num)).mul hgi).differentiable one_ne_zero).differentiableAt
      ((hfi.mul (hg.of_le (by norm_num))).differentiable one_ne_zero).differentiableAt]
    rw [fderiv_fun_mul (hf.differentiable (by norm_num)).differentiableAt
      (hgi.differentiable one_ne_zero).differentiableAt]
    rw [fderiv_fun_mul
      (hfi.differentiable one_ne_zero).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt]
    simp only [add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem mul_sq_le {a b C : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ C) :
    (a * b) ^ 2 ≤ C ^ 2 * b ^ 2 := by
  have hab : |a * b| ≤ C * |b| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  calc
    (a * b) ^ 2 = |a * b| ^ 2 := (sq_abs (a * b)).symm
    _ ≤ (C * |b|) ^ 2 := (sq_le_sq₀ (abs_nonneg (a * b))
      (mul_nonneg hC (abs_nonneg b))).2 hab
    _ = C ^ 2 * b ^ 2 := by rw [mul_pow, sq_abs]

private theorem two_sq_le (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

private theorem four_sq_le (w x y z : ℝ) :
    (w + x + y + z) ^ 2 ≤ 4 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [two_sq_le (w + x) (y + z), two_sq_le w x, two_sq_le y z,
    sq_nonneg (w + x), sq_nonneg (y + z)]

/-- Every first reading of the product is controlled by its value and matching first reading. -/
theorem productJet_first_sq_le {a u : PlaneScalarJet} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : |a.value| ≤ C) (ha1 : ∀ i, |a.first i| ≤ C) (i : Fin 2) :
    (productJet a u).first i ^ 2 ≤
      2 * C ^ 2 * (u.first i ^ 2 + u.value ^ 2) := by
  have h0 := mul_sq_le hC ha0 (b := u.first i)
  have h1 := mul_sq_le hC (ha1 i) (b := u.value)
  have hs := two_sq_le (a.value * u.first i) (a.first i * u.value)
  unfold productJet
  nlinarith

/-- Every ordered second reading has the full four-term Leibniz bound. -/
theorem productJet_second_sq_le {a u : PlaneScalarJet} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : |a.value| ≤ C) (ha1 : ∀ i, |a.first i| ≤ C)
    (ha2 : ∀ i j, |a.second i j| ≤ C) (i j : Fin 2) :
    (productJet a u).second i j ^ 2 ≤
      4 * C ^ 2 * (u.second i j ^ 2 + u.first i ^ 2 +
        u.first j ^ 2 + u.value ^ 2) := by
  have h0 := mul_sq_le hC ha0 (b := u.second i j)
  have h1 := mul_sq_le hC (ha1 j) (b := u.first i)
  have h2 := mul_sq_le hC (ha1 i) (b := u.first j)
  have h3 := mul_sq_le hC (ha2 i j) (b := u.value)
  have hs := four_sq_le (a.value * u.second i j) (a.first j * u.first i)
    (a.first i * u.first j) (a.second i j * u.value)
  unfold productJet
  nlinarith

/-- A uniform bound for the fixed multiplier's complete two-jet gives one uniform bound for the
full seven-slot product jet.  The deliberately coarse constant `70` is independent of the varying
scalar and of the point at which the jets are read. -/
theorem energy_productJet_le {a u : PlaneScalarJet} {C : ℝ} (hC : 0 ≤ C)
    (ha0 : |a.value| ≤ C) (ha1 : ∀ i, |a.first i| ≤ C)
    (ha2 : ∀ i j, |a.second i j| ≤ C) :
    energy (productJet a u) ≤ 70 * C ^ 2 * energy u := by
  have hv := mul_sq_le hC ha0 (b := u.value)
  have hf0 := productJet_first_sq_le hC ha0 ha1 0 (u := u)
  have hf1 := productJet_first_sq_le hC ha0 ha1 1 (u := u)
  have hs00 := productJet_second_sq_le hC ha0 ha1 ha2 0 0 (u := u)
  have hs01 := productJet_second_sq_le hC ha0 ha1 ha2 0 1 (u := u)
  have hs10 := productJet_second_sq_le hC ha0 ha1 ha2 1 0 (u := u)
  have hs11 := productJet_second_sq_le hC ha0 ha1 ha2 1 1 (u := u)
  simp only [productJet] at hf0 hf1 hs00 hs01 hs10 hs11
  simp only [energy, productJet, Fin.sum_univ_two]
  nlinarith [sq_nonneg (u.value), sq_nonneg (u.first 0), sq_nonneg (u.first 1),
    sq_nonneg (u.second 0 0), sq_nonneg (u.second 0 1),
    sq_nonneg (u.second 1 0), sq_nonneg (u.second 1 1), sq_nonneg C]

/-- On a compact set, multiplication by one fixed C2 scalar has a single seven-slot jet bound. -/
theorem exists_energy_classicalJet_mul_le {K : Set CoordinatePlane} (hK : IsCompact K)
    {f : CoordinatePlane → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ u : PlaneScalarJet,
      energy (productJet (classicalJet f x) u) ≤ 70 * C ^ 2 * energy u := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_classicalJet_bound hK hf
  refine ⟨C, hC, fun x hx u ↦ ?_⟩
  obtain ⟨h0, h1, h2⟩ := hbound x hx
  exact energy_productJet_le (zero_le_one.trans hC) h0 h1 h2

end SteklovLean.FullChartPlateauJetMultiplier

section AxiomCheck

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.value_sq_le_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.value_sq_le_energy

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.first_sq_le_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.first_sq_le_energy

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.second_sq_le_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.second_sq_le_energy

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.exists_uniform_classicalJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.exists_uniform_classicalJet_bound

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.classicalJet_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.classicalJet_mul

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.productJet_first_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.productJet_first_sq_le

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.productJet_second_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.productJet_second_sq_le

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.energy_productJet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.energy_productJet_le

/-- info: 'SteklovLean.FullChartPlateauJetMultiplier.exists_energy_classicalJet_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartPlateauJetMultiplier.exists_energy_classicalJet_mul_le

end AxiomCheck
