module

public import SteklovLean.BoundaryWeakAngularDerivative

@[expose] public section

/-!
# Recovering the installed H³/² carrier from its H¹/² derivative graph

The value and angular derivative belong to the original B12 space. Their
Fourier derivative relation recovers a unique element of the original B32
space, with an exact norm identity. This algebraic step does not assume or
assert a weak chain rule for physical chart changes.
-/

noncomputable section

open MeasureTheory Function
open scoped Topology

namespace SteklovLean.BoundaryH32DerivativeGraph

open BoundaryCircle BoundaryCircle.ActualBoundarySobolevScale
open BoundaryCircle.IntrinsicHsFractional BoundaryTangentialDerivative

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  [DecidableEq κ] [Nonempty κ]

/-- The installed inclusion and derivative split the full H³/² norm exactly. -/
theorem norm_sq_eq (f : B32 κ) :
    ‖f‖ ^ 2 = ‖j32 f‖ ^ 2 + ‖angularDerivative f‖ ^ 2 :=
  b32_norm_sq_eq_deriv f

private theorem j32_injective : Injective (j32 (κ := κ)) :=
  conjugateSymmetricFiniteHsInclusion_injective (by norm_num)

/-- A value and derivative in H¹/² with the actual angular Fourier relation
determine one and only one element of the installed H³/² space. -/
theorem exists_unique_lift (f g : B12 κ)
    (hderiv : ∀ p : κ × ℤ, g.1 p = Complex.I * (p.2 : ℂ) * f.1 p) :
    ∃! F : B32 κ, j32 F = f ∧ angularDerivative F = g := by
  have hw (p : κ × ℤ) :
      (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * ‖f.1 p‖ ^ 2 =
        (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖f.1 p‖ ^ 2 +
        (1 + (p.2 : ℝ) ^ 2) ^ (1 / 2 : ℝ) * ‖g.1 p‖ ^ 2 := by
    rw [hderiv, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
      mul_pow, sq_abs, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one]
    ring
  have hsum : Summable fun p : κ × ℤ ↦
      (1 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) * ‖f.1 p‖ ^ 2 :=
    ((summable_finiteHs_weight f.1).add (summable_finiteHs_weight g.1)).congr
      (fun p ↦ (hw p).symm)
  let V : FiniteHs κ (3 / 2) := (memLp_of_summable_weight (⇑f.1) hsum).toLp (⇑f.1)
  have hV (p : κ × ℤ) : V p = f.1 p :=
    finiteHs_ae_eq_pointwise_functions (MemLp.coeFn_toLp _) p
  let F : B32 κ := ⟨V, by intro p; rw [hV, hV]; exact f.2 p⟩
  have hj : j32 F = f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    exact (j32_apply_coeff F p).trans (hV p)
  have hd : angularDerivative F = g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [] with p
    rw [angularDerivative_coeff]
    change Complex.I * (p.2 : ℂ) * V p = g.1 p
    rw [hV, hderiv]
  exact ⟨F, ⟨hj, hd⟩, fun G hG ↦ j32_injective (hG.1.trans hj.symm)⟩

/-- The unique reconstruction on the original coefficient carrier. -/
def lift (f g : B12 κ)
    (hderiv : ∀ p : κ × ℤ, g.1 p = Complex.I * (p.2 : ℂ) * f.1 p) : B32 κ :=
  (exists_unique_lift f g hderiv).exists.choose

theorem lift_readings (f g : B12 κ)
    (hderiv : ∀ p : κ × ℤ, g.1 p = Complex.I * (p.2 : ℂ) * f.1 p) :
    j32 (lift f g hderiv) = f ∧ angularDerivative (lift f g hderiv) = g :=
  (exists_unique_lift f g hderiv).exists.choose_spec

theorem norm_lift_sq (f g : B12 κ)
    (hderiv : ∀ p : κ × ℤ, g.1 p = Complex.I * (p.2 : ℂ) * f.1 p) :
    ‖lift f g hderiv‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  rw [norm_sq_eq, (lift_readings f g hderiv).1, (lift_readings f g hderiv).2]

/-- Once the derivative relation has been proved for two bounded operators,
their joint lift is bounded and has both exact readings and exact norm.
The relation remains an explicit obligation for any geometric application. -/
theorem exists_bounded_lift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A D : X →L[ℝ] B12 κ)
    (hderiv : ∀ x (p : κ × ℤ), (D x).1 p = Complex.I * (p.2 : ℂ) * (A x).1 p) :
    ∃ T : X →L[ℝ] B32 κ, j32.comp T = A ∧ angularDerivative.comp T = D ∧
      ∀ x, ‖T x‖ ^ 2 = ‖A x‖ ^ 2 + ‖D x‖ ^ 2 := by
  let V (x : X) := lift (A x) (D x) (hderiv x)
  have hV (x : X) : j32 (V x) = A x ∧ angularDerivative (V x) = D x :=
    lift_readings (A x) (D x) (hderiv x)
  let L : X →ₗ[ℝ] B32 κ := {
    toFun := V
    map_add' x y := j32_injective (by simp only [map_add, (hV _).1])
    map_smul' r x := j32_injective (by simp only [map_smul, (hV _).1, RingHom.id_apply]) }
  have hnorm (x : X) : ‖V x‖ ^ 2 = ‖A x‖ ^ 2 + ‖D x‖ ^ 2 :=
    norm_lift_sq (A x) (D x) (hderiv x)
  have hb (x : X) : ‖L x‖ ≤ (‖A‖ + ‖D‖) * ‖x‖ := by
    change ‖V x‖ ≤ _
    have h : ‖V x‖ ≤ ‖A x‖ + ‖D x‖ := by
      nlinarith [hnorm x, norm_nonneg (V x), norm_nonneg (A x), norm_nonneg (D x)]
    calc
      _ ≤ ‖A x‖ + ‖D x‖ := h
      _ ≤ ‖A‖ * ‖x‖ + ‖D‖ * ‖x‖ := add_le_add (A.le_opNorm x) (D.le_opNorm x)
      _ = _ := by ring
  let T := L.mkContinuous (‖A‖ + ‖D‖) hb
  exact ⟨T, ContinuousLinearMap.ext (fun x ↦ (hV x).1),
    ContinuousLinearMap.ext (fun x ↦ (hV x).2), hnorm⟩

private theorem coeff_of_weak (f g : B12 κ)
    (h : ∀ k : κ, BoundaryWeakAngularDerivative.HasWeakAngularDeriv
      (BoundaryRealL2.complexify (i12 f k)) (BoundaryRealL2.complexify (i12 g k)))
    (p : κ × ℤ) : g.1 p = Complex.I * (p.2 : ℂ) * f.1 p := by
  have hc (u : B12 κ) : fourierCoeff (BoundaryRealL2.complexify (i12 u p.1)) p.2 = u.1 p := by
    rw [i12_apply_synthesis]
    exact fourierCoeff_realField _ u p
  simpa only [hc] using BoundaryWeakAngularDerivative.coeff_of_hasWeakAngularDeriv (h p.1) p.2

/-- Genuine weak differentiation of the actual synthesized H¹/² fields is
sufficient for unique H³/² reconstruction, without a supplied Fourier relation. -/
theorem exists_unique_lift_of_weak (f g : B12 κ)
    (h : ∀ k : κ, BoundaryWeakAngularDerivative.HasWeakAngularDeriv
      (BoundaryRealL2.complexify (i12 f k)) (BoundaryRealL2.complexify (i12 g k))) :
    ∃! F : B32 κ, j32 F = f ∧ angularDerivative F = g :=
  exists_unique_lift f g (coeff_of_weak f g h)

/-- The operator reconstruction can be applied using the actual weak
integral identity. The physical chain rule supplying this identity is a
separate analytic obligation, not part of the definition of the lift. -/
theorem exists_bounded_lift_of_weak {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A D : X →L[ℝ] B12 κ)
    (h : ∀ x (k : κ), BoundaryWeakAngularDerivative.HasWeakAngularDeriv
      (BoundaryRealL2.complexify (i12 (A x) k)) (BoundaryRealL2.complexify (i12 (D x) k))) :
    ∃ T : X →L[ℝ] B32 κ, j32.comp T = A ∧ angularDerivative.comp T = D ∧
      ∀ x, ‖T x‖ ^ 2 = ‖A x‖ ^ 2 + ‖D x‖ ^ 2 :=
  exists_bounded_lift A D (fun x ↦ coeff_of_weak (A x) (D x) (h x))

end SteklovLean.BoundaryH32DerivativeGraph

section AxiomCheck

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.norm_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.norm_sq_eq

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.exists_unique_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.exists_unique_lift

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.lift

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.lift_readings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.lift_readings

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.norm_lift_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.norm_lift_sq

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.exists_bounded_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.exists_bounded_lift

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.exists_unique_lift_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.exists_unique_lift_of_weak

/-- info: 'SteklovLean.BoundaryH32DerivativeGraph.exists_bounded_lift_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryH32DerivativeGraph.exists_bounded_lift_of_weak

end AxiomCheck
