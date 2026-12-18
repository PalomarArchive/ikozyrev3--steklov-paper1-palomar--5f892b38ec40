module

public import SteklovLean.HalfSpaceDifferenceFluxEquation

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ContDiff BigOperators
namespace SteklovLean.HalfSpaceEnergyIntegration
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- All terms of the actual localized difference energy are integrable from L2 data. -/
theorem terms (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (J A : Fin 2 → CoordinatePlane → ℝ) (f : CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (hA : ∀ i, MemLp (A i) 2 ν) (hf : MemLp f 2 ν) (a : ℝ) :
    let P := fun x ↦ (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2
    let Q := fun x ↦ ∑ i : Fin 2, difference (A i) a x *
      ((η x)^2 * difference (J i) a x +
        fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i) * difference f a x)
    Integrable P ν ∧ Integrable Q ν ∧
      Integrable (fun x ↦ ∑ i : Fin 2, (J i x)^2) ν ∧
      Integrable (fun x ↦ (difference f a x)^2) ν := by
  intro P Q
  have hηL : MemLp η ⊤ ν := hη.continuous.memLp_top_of_hasCompactSupport hc ν
  have hc2 : HasCompactSupport (fun x ↦ (η x)^2) := by
    have hh := hc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at hh
    simpa only [pow_two] using hh
  have hη2 : MemLp (fun x ↦ (η x)^2) ⊤ ν :=
    (hη.continuous.pow 2).memLp_top_of_hasCompactSupport hc2 ν
  have hd (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i)) ⊤ ν :=
    (((hη.pow 2).continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hc2.fderiv_apply ℝ (coordinateAxis i)) ν
  have hp (i : Fin 2) := (hηL.fun_mul (r := 2) (memLp (hJ i) a)).integrable_sq
  have hq (i : Fin 2) := (memLp (hA i) a).integrable_mul
    ((hη2.fun_mul (r := 2) (memLp (hJ i) a)).add ((hd i).fun_mul (r := 2) (memLp hf a)))
  refine ⟨?_, ?_, ?_, (memLp hf a).integrable_sq⟩
  · apply ((hp 0).add (hp 1)).congr
    filter_upwards [] with x
    simp only [P, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
    ring
  · apply ((hq 0).add (hq 1)).congr
    filter_upwards [] with x
    simp only [Q, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  · apply ((hJ 0).integrable_sq.add (hJ 1).integrable_sq).congr
    filter_upwards [] with x
    simp only [Fin.sum_univ_two, Pi.add_apply]

/-- Integrate an established pointwise energy comparison with every term justified.
The pointwise comparison remains explicit, to be supplied by the original geometric bound. -/
theorem bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (J A : Fin 2 → CoordinatePlane → ℝ) (f : CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (hA : ∀ i, MemLp (A i) 2 ν) (hf : MemLp f 2 ν)
    (a κ B D : ℝ) :
    let P := fun x ↦ (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2
    let Q := fun x ↦ ∑ i : Fin 2, difference (A i) a x *
      ((η x)^2 * difference (J i) a x +
        fderiv ℝ (fun y ↦ (η y)^2) x (coordinateAxis i) * difference f a x)
    (∀ᵐ x ∂ν, κ^2 * P x ≤ 2*κ * Q x + B*(∑ i : Fin 2, (J i x)^2) + D*(difference f a x)^2) →
    κ^2 * (∫ x, P x ∂ν) ≤ 2*κ * (∫ x, Q x ∂ν) +
      B*(∫ x, ∑ i : Fin 2, (J i x)^2 ∂ν) + D*(∫ x, (difference f a x)^2 ∂ν) := by
  intro P Q hb
  obtain ⟨hP, hQ, hG, hS⟩ := terms η hη hc J A f hJ hA hf a
  have hq : Integrable (fun x ↦ 2*κ*Q x) ν := hQ.const_mul _
  have hg : Integrable (fun x ↦ B*(∑ i : Fin 2, (J i x)^2)) ν := hG.const_mul B
  have hs : Integrable (fun x ↦ D*(difference f a x)^2) ν := hS.const_mul D
  have hsum : Integrable (fun x ↦ 2*κ*Q x+B*(∑ i : Fin 2, (J i x)^2)) ν := hq.add hg
  have hright : Integrable (fun x ↦ 2*κ*Q x+B*(∑ i : Fin 2, (J i x)^2)+D*(difference f a x)^2) ν :=
    hsum.add hs
  have hi := integral_mono_ae (hP.const_mul (κ^2)) hright hb
  rw [integral_add hsum hs, integral_add hq hg] at hi
  simpa only [integral_const_mul] using hi

end SteklovLean.HalfSpaceEnergyIntegration

/-- info: 'SteklovLean.HalfSpaceEnergyIntegration.terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyIntegration.terms

/-- info: 'SteklovLean.HalfSpaceEnergyIntegration.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceEnergyIntegration.bound
