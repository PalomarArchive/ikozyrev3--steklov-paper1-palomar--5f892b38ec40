module

public import SteklovLean.HalfSpaceCutoffSourceEnergy
public import SteklovLean.HalfSpaceEnergyIntegration

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff BigOperators
namespace SteklovLean.HalfSpaceTotalSourceEnergy
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- The compact tangential energy and tangential mass are bounded by their
whole-half-plane two-direction counterparts, with actual integrability. -/
theorem directional (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (J : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) (a : ℝ) (K : Set CoordinatePlane) :
    (∫ x in K, (η x)^2 * (difference (J 1) a x)^2 ∂ν) ≤
      (∫ x, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2 ∂ν) ∧
    (∫ x, (J 1 x)^2 ∂ν) ≤ (∫ x, ∑ i : Fin 2, (J i x)^2 ∂ν) := by
  have hηtop := hη.continuous.memLp_top_of_hasCompactSupport hc ν
  have hi : Integrable (fun x ↦ (η x)^2 * (difference (J 1) a x)^2) ν := by
    simpa only [mul_pow, mul_comm] using (hηtop.mul' (r := 2) (memLp (hJ 1) a)).integrable_sq
  obtain ⟨hP, _, hmass, _⟩ := HalfSpaceEnergyIntegration.terms η hη hc J J (J 1) hJ hJ (hJ 1) a
  refine ⟨(setIntegral_le_integral hi (Eventually.of_forall (fun x ↦ by positivity))).trans
    (integral_mono hi hP ?_), integral_mono (hJ 1).integrable_sq hmass ?_⟩
  · intro x
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (difference (J 0) a x), sq_nonneg (η x)]
  · intro x
    simp only [Fin.sum_univ_two]
    nlinarith [sq_nonneg (J 0 x)]

/-- The undifferentiated source pairing costs a small part of the TOTAL energy.
All derivative bounds are on the same smooth cutoff and are global. -/
theorem source_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η)
    {u : ℕ → CoordinatePlane → ℝ} {f R : CoordinatePlane → ℝ}
    (J : Fin 2 → CoordinatePlane → ℝ)
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) upperHalfPlane)
    (huL : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 ν).toReal) atTop (𝓝 0))
    (hDu : ∀ n, MemLp (withinPartial (u n) 1) 2 ν) (hJ : ∀ i, MemLp (J i) 2 ν)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (u n) 1 x-J 1 x) 2 ν).toReal)
      atTop (𝓝 0)) (a D ε : ℝ) (hD0 : 0 ≤ D) (hε : 0 < ε) (hR : MemLp R 2 ν)
    (hr : ∀ x, (η x)^2 ≤ 1)
    (hD : ∀ x, (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i))^2) ≤ D) :
    let Q := difference (fun x ↦ (η x)^2 * difference f a x) (-a)
    Integrable (fun x ↦ R x * Q x) ν ∧
    |∫ x, R x * Q x ∂ν| ≤
      ε*(2*(∫ x, (η x)^2 * ∑ i : Fin 2, (difference (J i) a x)^2 ∂ν) +
        8*D*(∫ x, ∑ i : Fin 2, (J i x)^2 ∂ν)) +
        (4*ε)⁻¹*(∫ x, (R x)^2 ∂ν) := by
  intro Q
  obtain ⟨hi, hb⟩ := HalfSpaceCutoffSourceEnergy.source_bound η hη hc (Subset.refl _)
    hu huL hf hv hDu (hJ 1) hd a D ε hD0 hε hR (fun x _ ↦ hr x) (by
      intro x hx
      have hh := hD x
      simp only [Fin.sum_univ_two] at hh
      nlinarith [sq_nonneg (fderiv ℝ η x (coordinateAxis 0))])
  have he := directional η (hη.of_le (by norm_num)) hc J hJ a (tsupport η)
  have hb' := hb.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he.1 (by norm_num))
      (mul_le_mul_of_nonneg_left he.2 (by positivity))) hε.le) le_rfl)
  exact ⟨by simpa only [mul_comm] using hi, by simpa only [mul_comm] using hb'⟩

/-- Explicit epsilon absorption with no step-dependent coefficient. The scalar
remainder is controlled by the same first-reading mass. -/
theorem absorb {κ B C D E M S L Q : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hscalar : S ≤ M)
    (henergy : κ^2*E ≤ -(2*κ)*Q+B*M+C*D*S)
    (hsource : ∀ ε : ℝ, 0 < ε → |Q| ≤ ε*(2*E+8*D*M)+(4*ε)⁻¹*L) :
    E ≤ ((2*B+4*κ^2*D+2*C*D)*M+8*L)/κ^2 := by
  have hε : 0 < κ/8 := by positivity
  have hs := mul_le_mul_of_nonneg_left (hsource (κ/8) hε) (show 0 ≤ 2*κ by positivity)
  have hi : 2*κ*(4*(κ/8))⁻¹ = 4 := by
    field_simp
    <;> ring
  have hiL := congrArg (fun t : ℝ ↦ t*L) hi
  have hq := mul_le_mul_of_nonneg_left (neg_le_abs Q) (show 0 ≤ 2*κ by positivity)
  have hm := mul_le_mul_of_nonneg_left hscalar (show 0 ≤ C*D by positivity)
  apply (le_div_iff₀ (sq_pos_of_pos hκ)).mpr
  nlinarith [hs, hiL, hq, hm]

end SteklovLean.HalfSpaceTotalSourceEnergy

/-- info: 'SteklovLean.HalfSpaceTotalSourceEnergy.directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTotalSourceEnergy.directional

/-- info: 'SteklovLean.HalfSpaceTotalSourceEnergy.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTotalSourceEnergy.source_bound

/-- info: 'SteklovLean.HalfSpaceTotalSourceEnergy.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceTotalSourceEnergy.absorb
