module

public import SteklovLean.HalfSpaceDifferenceIntegration
public import SteklovLean.HalfSpaceDoubleDifferenceLimit

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ContDiff
namespace SteklovLean.HalfSpaceDifferenceFluxEquation
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- Move the backward difference onto the flux. The load is kept undifferentiated. -/
theorem transfer (A L : Fin 2 → CoordinatePlane → ℝ) (R q : CoordinatePlane → ℝ)
    (hA : ∀ i, MemLp (A i) 2 ν) (hL : ∀ i, MemLp (L i) 2 ν)
    (hR : MemLp R 2 ν) (hq : MemLp q 2 ν) (a : ℝ)
    (he : (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * difference (L i) (-a) x) =
      ∫ x in upperHalfPlane, R x * q x) :
    Integrable (fun x ↦ ∑ i : Fin 2, difference (A i) a x * L i x) ν ∧
    Integrable (fun x ↦ R x * q x) ν ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x * L i x) =
      -(∫ x in upperHalfPlane, R x * q x) := by
  have hp (i : Fin 2) := HalfSpaceDifferenceIntegration.integration_by_parts (hA i) (hL i) a
  have hi (i : Fin 2) : Integrable (fun x ↦ difference (A i) a x * L i x) ν := (hp i).1
  have hj (i : Fin 2) : Integrable (fun x ↦ A i x * difference (L i) (-a) x) ν := (hp i).2.1
  refine ⟨?_, hR.integrable_mul hq, ?_⟩
  · have hh := (hi 0).add (hi 1)
    change Integrable (fun x ↦ difference (A 0) a x * L 0 x + difference (A 1) a x * L 1 x) ν at hh
    simpa only [Fin.sum_univ_two] using hh
  · simp only [Fin.sum_univ_two] at he ⊢
    rw [integral_add (hi 0) (hi 1), (hp 0).2.2, (hp 1).2.2]
    rw [integral_add (hj 0) (hj 1)] at he
    rw [← he]
    ring

/-- Signed energy identity for the full cutoff derivative. This does not
require any derivative of the L2 load or any second weak derivative of g. -/
theorem cutoff (A : Fin 2 → CoordinatePlane → ℝ) (R g : CoordinatePlane → ℝ)
    (J : Fin 2 → CoordinatePlane → ℝ) (hA : ∀ i, MemLp (A i) 2 ν)
    (hR : MemLp R 2 ν) (hg : MemLp g 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (c : CoordinatePlane → ℝ) (hc : ContDiff ℝ 1 c) (hcc : HasCompactSupport c) (a : ℝ) :
    let L := fun i x ↦ c x * difference (J i) a x +
      fderiv ℝ c x (coordinateAxis i) * difference g a x
    let q := difference (fun x ↦ c x * difference g a x) (-a)
    (∫ x in upperHalfPlane, ∑ i : Fin 2, A i x * difference (L i) (-a) x) =
      (∫ x in upperHalfPlane, R x * q x) →
    Integrable (fun x ↦ ∑ i : Fin 2, difference (A i) a x * L i x) ν ∧
    Integrable (fun x ↦ R x * q x) ν ∧
    (∫ x in upperHalfPlane, ∑ i : Fin 2, difference (A i) a x * L i x) =
      -(∫ x in upperHalfPlane, R x * q x) := by
  intro L q he
  have hct : MemLp c ⊤ ν := hc.continuous.memLp_top_of_hasCompactSupport hcc ν
  have hdc (i : Fin 2) : MemLp (fun x ↦ fderiv ℝ c x (coordinateAxis i)) ⊤ ν :=
    ((hc.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hcc.fderiv_apply ℝ (coordinateAxis i)) ν
  have hL (i : Fin 2) : MemLp (L i) 2 ν :=
    (hct.fun_mul (memLp (hJ i) a)).add ((hdc i).fun_mul (memLp hg a))
  have hq : MemLp q 2 ν := memLp (hct.fun_mul (memLp hg a)) (-a)
  exact transfer A L R q hA hL hR hq a he

end SteklovLean.HalfSpaceDifferenceFluxEquation

/-- info: 'SteklovLean.HalfSpaceDifferenceFluxEquation.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceFluxEquation.transfer

/-- info: 'SteklovLean.HalfSpaceDifferenceFluxEquation.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceDifferenceFluxEquation.cutoff
