module

public import SteklovLean.HalfSpaceGreenDensityTransfer

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace SteklovLean.HalfSpaceWeakTestLimit
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
local notation "ν" => volume.restrict upperHalfPlane

/-- A weak equation with common L2 flux/load passes to actual L2 limits of
values and both test-derivative slots. -/
theorem equation (A : Fin 2 → CoordinatePlane → ℝ) (R : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hR : MemLp R 2 ν)
    {f : ℕ → CoordinatePlane → ℝ} {g : CoordinatePlane → ℝ}
    {d : Fin 2 → ℕ → CoordinatePlane → ℝ} {J : Fin 2 → CoordinatePlane → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ν) (hg : MemLp g 2 ν)
    (hd : ∀ i n, MemLp (d i n) 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (ht : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f n x - g x) 2 ν).toReal) atTop (𝓝 0))
    (htd : ∀ i, Tendsto (fun n ↦ (eLpNorm (fun x ↦ d i n x - J i x) 2 ν).toReal) atTop (𝓝 0))
    (H : ∀ n, (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * d i n x) =
      ∫ x in upperHalfPlane, R x * f n x) :
    Integrable (fun x ↦ ∑ i : Fin 2, A i x * J i x) ν ∧
    Integrable (fun x ↦ R x * g x) ν ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * J i x) =
      ∫ x in upperHalfPlane, R x * g x := by
  have hdm (i : Fin 2) (n : ℕ) : Integrable (fun x ↦ A i x * d i n x) ν :=
    (hA i).integrable_mul (hd i n)
  have hJm (i : Fin 2) : Integrable (fun x ↦ A i x * J i x) ν :=
    (hA i).integrable_mul (hJ i)
  have hp (i : Fin 2) : Tendsto (fun n ↦ ∫ x, A i x * d i n x ∂ν) atTop
      (𝓝 (∫ x, A i x * J i x ∂ν)) := by
    simpa only [mul_comm] using HalfSpaceGreenDensityTransfer.integral_mul_tendsto
      (hA i) (hd i) (hJ i) (htd i)
  have hr : Tendsto (fun n ↦ ∫ x, R x * f n x ∂ν) atTop (𝓝 (∫ x, R x * g x ∂ν)) := by
    simpa only [mul_comm] using HalfSpaceGreenDensityTransfer.integral_mul_tendsto hR hf hg ht
  have hsum := (hp 0).add (hp 1)
  have he (n : ℕ) : (∫ x, A 0 x * d 0 n x ∂ν) + (∫ x, A 1 x * d 1 n x ∂ν) =
      ∫ x, R x * f n x ∂ν := by
    have hh := H n
    simp only [Fin.sum_univ_two] at hh
    rw [integral_add (hdm 0 n) (hdm 1 n)] at hh
    exact hh
  have hlim := tendsto_nhds_unique hsum (hr.congr (fun n ↦ (he n).symm))
  have hm := (hJm 0).add (hJm 1)
  change Integrable (fun x ↦ A 0 x * J 0 x + A 1 x * J 1 x) ν at hm
  refine ⟨by simpa only [Fin.sum_univ_two] using hm, hR.integrable_mul hg, ?_⟩
  simp only [Fin.sum_univ_two]
  rw [integral_add (hJm 0) (hJm 1)]
  exact hlim

end SteklovLean.HalfSpaceWeakTestLimit

/-- info: 'SteklovLean.HalfSpaceWeakTestLimit.equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceWeakTestLimit.equation
