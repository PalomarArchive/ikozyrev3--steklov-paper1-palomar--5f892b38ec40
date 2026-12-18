module

public import SteklovLean.PlaneDifferenceConvergence
public import SteklovLean.PlaneDifferenceTest
public import SteklovLean.HalfSpaceGreenDensityTransfer

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace SteklovLean.PlaneDifferenceDerivative
open PlaneDifferenceIntegration

/-- Classical directional derivatives commute with the literal signed finite difference. -/
theorem derivative {u : ℝ × ℝ → ℝ} (hu : Differentiable ℝ u)
    (v : ℝ × ℝ) (h : ℝ) (x w : ℝ × ℝ) :
    fderiv ℝ (quotient u v h) x w =
      quotient (fun y ↦ fderiv ℝ u y w) v h x := by
  have hs : HasFDerivAt (fun y : ℝ × ℝ ↦ y + h • v)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).add_const _
  have hd := ((hu (x + h • v)).hasFDerivAt.comp x hs).sub (hu x).hasFDerivAt
  have hh := hd.const_smul h⁻¹
  have he : quotient u v h = fun y ↦ h⁻¹ • (u (y + h • v) - u y) := by
    funext y
    simp only [quotient, smul_eq_mul, div_eq_mul_inv, mul_comm]
  change HasFDerivAt (fun y ↦ h⁻¹ • (u (y + h • v) - u y)) _ x at hh
  rw [he, hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    quotient, div_eq_mul_inv, mul_comm]

/-- Convergent classical first derivatives give convergent actual derivatives of
finite differences, at every fixed step. The limit slots are not assumed classical. -/
theorem first_tendsto {u : ℕ → ℝ × ℝ → ℝ} {G : ℝ × ℝ → ℝ}
    (hu : ∀ n, Differentiable ℝ (u n)) (w : ℝ × ℝ)
    (hD : ∀ n, MemLp (fun x ↦ fderiv ℝ (u n) x w) 2 volume)
    (hG : MemLp G 2 volume)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x w - G x)
      2 volume).toReal) atTop (𝓝 0)) (v : ℝ × ℝ) (h : ℝ) :
    (∀ n, MemLp (fun x ↦ fderiv ℝ (quotient (u n) v h) x w) 2 volume) ∧
    Tendsto (fun n ↦ (eLpNorm (fun x ↦
      fderiv ℝ (quotient (u n) v h) x w - quotient G v h x) 2 volume).toReal)
      atTop (𝓝 0) := by
  constructor
  · intro n
    simpa only [derivative (hu n) v h] using PlaneDifferenceIntegration.memLp (hD n) v h
  · have he (n : ℕ) (x : ℝ × ℝ) := derivative (hu n) v h x w
    simp_rw [he]
    exact PlaneDifferenceConvergence.tendsto hD hG ht v h

/-- Pass a two-component divergence-form test equality to the approximation limit
at a fixed step. The coefficient flux and source are actual L2 functions. -/
theorem pass_equation {u : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    {G A : Fin 2 → ℝ × ℝ → ℝ} {ρ : ℝ × ℝ → ℝ}
    (hu : ∀ n, Differentiable ℝ (u n))
    (huL : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x - f x) 2 volume).toReal)
      atTop (𝓝 0)) (w : Fin 2 → ℝ × ℝ)
    (hD : ∀ n i, MemLp (fun x ↦ fderiv ℝ (u n) x (w i)) 2 volume)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ fderiv ℝ (u n) x (w i) - G i x)
      2 volume).toReal) atTop (𝓝 0))
    (hA : ∀ i, MemLp (A i) 2 volume) (hρ : MemLp ρ 2 volume)
    (v : ℝ × ℝ) (h : ℝ)
    (he : ∀ n, (∑ i : Fin 2, ∫ x, fderiv ℝ (quotient (u n) v h) x (w i) * A i x) =
      ∫ x, quotient (u n) v h x * ρ x) :
    (∑ i : Fin 2, ∫ x, quotient (G i) v h x * A i x) =
      ∫ x, quotient f v h x * ρ x := by
  have hl (i : Fin 2) := first_tendsto hu (w i) (fun n ↦ hD n i) (hG i) (hd i) v h
  have hp (i : Fin 2) := HalfSpaceGreenDensityTransfer.integral_mul_tendsto
    (hA i) (hl i).1 (PlaneDifferenceIntegration.memLp (hG i) v h) (hl i).2
  have hr := HalfSpaceGreenDensityTransfer.integral_mul_tendsto hρ
    (fun n ↦ PlaneDifferenceIntegration.memLp (huL n) v h)
    (PlaneDifferenceIntegration.memLp hf v h)
    (PlaneDifferenceConvergence.tendsto huL hf hv v h)
  have hs := (hp 0).add (hp 1)
  have hs' : Tendsto (fun n ↦ ∑ i : Fin 2,
      ∫ x, fderiv ℝ (quotient (u n) v h) x (w i) * A i x)
      atTop (𝓝 (∑ i : Fin 2, ∫ x, quotient (G i) v h x * A i x)) := by
    simpa only [Fin.sum_univ_two] using hs
  exact tendsto_nhds_unique (hs'.congr he) hr

end SteklovLean.PlaneDifferenceDerivative

/-- info: 'SteklovLean.PlaneDifferenceDerivative.derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceDerivative.derivative

/-- info: 'SteklovLean.PlaneDifferenceDerivative.first_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceDerivative.first_tendsto

/-- info: 'SteklovLean.PlaneDifferenceDerivative.pass_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.PlaneDifferenceDerivative.pass_equation
