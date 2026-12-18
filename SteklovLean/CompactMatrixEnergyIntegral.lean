module

public import SteklovLean.MatrixEnergyAbsorption
public import SteklovLean.WeakLocalMultiplier
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace SteklovLean.CompactMatrixEnergyIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- Every term of the compact matrix energy has genuine integrability from
local L2 readings and continuous compact coefficients. -/
theorem integrability {K : Set E} (hK : IsCompact K)
    (a b : Fin 2 → Fin 2 → E → ℝ) (η : E → ℝ) (d : Fin 2 → E → ℝ)
    (ξ g : Fin 2 → E → ℝ) (s : E → ℝ)
    (ha : ∀ i j, ContinuousOn (a i j) K) (hb : ∀ i j, ContinuousOn (b i j) K)
    (hη : ContinuousOn η K) (hd : ∀ i, ContinuousOn (d i) K)
    (hξ : ∀ i, MemLp (ξ i) 2 (μ.restrict K)) (hg : ∀ i, MemLp (g i) 2 (μ.restrict K))
    (hs : MemLp s 2 (μ.restrict K)) :
    IntegrableOn (fun x ↦ η x^2 * ∑ i : Fin 2, (ξ i x)^2) K μ ∧
    IntegrableOn (fun x ↦ ∑ i : Fin 2, (η x^2*ξ i x+2*η x*d i x*s x)*
      ((∑ j : Fin 2, a i j x*ξ j x)+(∑ j : Fin 2, b i j x*g j x))) K μ := by
  have hm {f c : E → ℝ} (hf : MemLp f 2 (μ.restrict K)) (hc : ContinuousOn c K) :=
    WeakLocalMultiplier.memLp_mul_continuousOn_restrict_compact hf hK hc
  have hp i := (hm (hξ i) (hη.pow 2)).add
    (hm hs (((show ContinuousOn (fun _ : E ↦ (2 : ℝ)) K from continuousOn_const).mul hη).mul (hd i)))
  have hq i := ((hm (hξ 0) (ha i 0)).add (hm (hξ 1) (ha i 1))).add
    ((hm (hg 0) (hb i 0)).add (hm (hg 1) (hb i 1)))
  have hpair i := (hp i).integrable_mul (hq i)
  have hprincipal := ((hm (hξ 0) hη).integrable_sq).add ((hm (hξ 1) hη).integrable_sq)
  constructor
  · apply hprincipal.congr
    filter_upwards [] with x
    simp only [Fin.sum_univ_two, Pi.add_apply]
    ring
  · apply ((hpair 0).add (hpair 1)).congr
    filter_upwards [] with x
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]

/-- The absorbed pointwise inequality integrates with all terms justified.
The only coefficient bounds are local compact bounds; the resulting constants
are independent of the principal difference vector. -/
theorem bound {K : Set E} (hK : IsCompact K)
    (a b : Fin 2 → Fin 2 → E → ℝ) (η : E → ℝ) (d : Fin 2 → E → ℝ)
    (ξ g : Fin 2 → E → ℝ) (s : E → ℝ)
    (ha : ∀ i j, ContinuousOn (a i j) K) (hb : ∀ i j, ContinuousOn (b i j) K)
    (hη : ContinuousOn η K) (hd : ∀ i, ContinuousOn (d i) K)
    (hξ : ∀ i, MemLp (ξ i) 2 (μ.restrict K)) (hg : ∀ i, MemLp (g i) 2 (μ.restrict K))
    (hs : MemLp s 2 (μ.restrict K)) (κ A B D : ℝ) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hrange : ∀ x ∈ K, η x^2 ≤ 1)
    (hell : ∀ x ∈ K, κ*(∑ i : Fin 2, (ξ i x)^2) ≤
      ∑ i : Fin 2, ∑ j : Fin 2, ξ i x*a i j x*ξ j x)
    (haB : ∀ x ∈ K, (∑ i : Fin 2, ∑ j : Fin 2, (a i j x)^2) ≤ A)
    (hbB : ∀ x ∈ K, (∑ i : Fin 2, ∑ j : Fin 2, (b i j x)^2) ≤ B)
    (hdB : ∀ x ∈ K, (∑ i : Fin 2, (d i x)^2) ≤ D) :
    κ^2 * (∫ x in K, η x^2 * ∑ i : Fin 2, (ξ i x)^2 ∂μ) ≤
      2*κ * (∫ x in K, ∑ i : Fin 2, (η x^2*ξ i x+2*η x*d i x*s x)*
        ((∑ j : Fin 2, a i j x*ξ j x)+(∑ j : Fin 2, b i j x*g j x)) ∂μ) +
      (2+κ)*B*(∫ x in K, ∑ i : Fin 2, (g i x)^2 ∂μ) +
      (2*A+κ)*4*D*(∫ x in K, (s x)^2 ∂μ) := by
  let P := fun x ↦ η x^2 * ∑ i : Fin 2, (ξ i x)^2
  let Q := fun x ↦ ∑ i : Fin 2, (η x^2*ξ i x+2*η x*d i x*s x)*
    ((∑ j : Fin 2, a i j x*ξ j x)+(∑ j : Fin 2, b i j x*g j x))
  let R := fun x ↦ ∑ i : Fin 2, (g i x)^2
  obtain ⟨hP, hQ⟩ := integrability μ hK a b η d ξ g s ha hb hη hd hξ hg hs
  have hR : Integrable R (μ.restrict K) := by
    apply ((hg 0).integrable_sq.add (hg 1).integrable_sq).congr
    filter_upwards [] with x
    simp only [R, Fin.sum_univ_two, Pi.add_apply]
  have hQc : Integrable (fun x ↦ 2*κ*Q x) (μ.restrict K) := hQ.const_mul (2*κ)
  have hRc : Integrable (fun x ↦ (2+κ)*B*R x) (μ.restrict K) := hR.const_mul ((2+κ)*B)
  have hSc : Integrable (fun x ↦ (2*A+κ)*4*D*(s x)^2) (μ.restrict K) :=
    hs.integrable_sq.const_mul ((2*A+κ)*4*D)
  have hsum : Integrable (fun x ↦ 2*κ*Q x+(2+κ)*B*R x) (μ.restrict K) := hQc.add hRc
  have hright : Integrable (fun x ↦ 2*κ*Q x+(2+κ)*B*R x+(2*A+κ)*4*D*(s x)^2)
      (μ.restrict K) := hsum.add hSc
  have hpw (x : E) (hx : x ∈ K) : κ^2*P x ≤
      2*κ*Q x + (2+κ)*B*R x + (2*A+κ)*4*D*(s x)^2 := by
    have he := MatrixEnergyAbsorption.localized (fun i j ↦ a i j x) (fun i j ↦ b i j x)
      (fun i ↦ ξ i x) (fun i ↦ g i x) (fun i ↦ d i x) κ (η x) (s x) hκ (hrange x hx) (hell x hx)
    have hg0 : 0 ≤ R x := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have hd0 : 0 ≤ ∑ i : Fin 2, (d i x)^2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
    have heB := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbB x hx) (show 0 ≤ 2+κ by linarith)) hg0
    have heA := mul_le_mul_of_nonneg_right
      (show 2*(∑ i : Fin 2, ∑ j : Fin 2, (a i j x)^2)+κ ≤ 2*A+κ by linarith [haB x hx])
      (show 0 ≤ 4*(s x)^2*(∑ i : Fin 2, (d i x)^2) by positivity)
    have heD := mul_le_mul_of_nonneg_left (hdB x hx)
      (show 0 ≤ (2*A+κ)*4*(s x)^2 by positivity)
    dsimp only [P, Q, R] at *
    nlinarith [he, heB, heA, heD]
  have hi := integral_mono_ae (hP.const_mul (κ^2)) hright
    (ae_restrict_of_forall_mem hK.measurableSet hpw)
  rw [integral_add hsum hSc, integral_add hQc hRc] at hi
  simpa only [integral_const_mul] using hi

end SteklovLean.CompactMatrixEnergyIntegral

/-- info: 'SteklovLean.CompactMatrixEnergyIntegral.integrability' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactMatrixEnergyIntegral.integrability

/-- info: 'SteklovLean.CompactMatrixEnergyIntegral.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CompactMatrixEnergyIntegral.bound
