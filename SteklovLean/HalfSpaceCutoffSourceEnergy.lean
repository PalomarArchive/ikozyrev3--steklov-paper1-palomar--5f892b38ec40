module

public import SteklovLean.CutoffSourceAbsorption
public import SteklovLean.HalfSpaceDifferenceSourceBound

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace SteklovLean.HalfSpaceCutoffSourceEnergy
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen HalfSpaceDirichletDifference
local notation "ν" => volume.restrict upperHalfPlane

/-- The full squared-cutoff derivative expression vanishes off the cutoff
support, even when the scalar readings have no pointwise regularity. -/
theorem off_support (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    (v : CoordinatePlane) (ξ s : CoordinatePlane → ℝ) {x : CoordinatePlane} (hx : x ∉ tsupport η) :
    η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x = 0 := by
  rw [CutoffSourceAbsorption.derivative_square η (hη.differentiable (by norm_num))]
  simp [image_eq_zero_of_notMem_tsupport hx]

/-- The whole-half-plane squared derivative integral equals its compact integral.
Its integrability and bound come from compact-local L2, not an undefined
integral convention. -/
theorem whole_integral (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (CoordinatePlane)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    (v : CoordinatePlane) (ξ s : CoordinatePlane → ℝ)
    (hξ : MemLp ξ 2 ((ν).restrict K)) (hs : MemLp s 2 ((ν).restrict K))
    (D : ℝ) (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x v)^2 ≤ D) :
    let J := fun x ↦ η x^2*ξ x+fderiv ℝ (fun z ↦ η z^2) x v*s x
    Integrable (fun x ↦ (J x)^2) ν ∧
    (∫ x, (J x)^2 ∂ν) = (∫ x in K, (J x)^2 ∂ν) ∧
    (∫ x, (J x)^2 ∂ν) ≤ 2*(∫ x in K, η x^2*ξ x^2 ∂ν)+8*D*(∫ x in K, s x^2 ∂ν) := by
  intro J
  have hz (x : CoordinatePlane) (hx : x ∉ K) : (J x)^2 = 0 := by
    have hn : x ∉ tsupport η := fun h ↦ hx (hηK h)
    simp only [J, off_support η hη v ξ s hn, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨hi, hb⟩ := CutoffSourceAbsorption.derivative_integral_bound ν hK η hη v ξ s hξ hs D hr hD
  have he : (∫ x in K, (J x)^2 ∂ν) = ∫ x, (J x)^2 ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hz
  exact ⟨hi.integrable_of_forall_notMem_eq_zero hz, he.symm, he ▸ hb⟩

/-- For actual H1 approximation data, the whole-half-plane derivative square of
an inner energy test is controlled by a compact gradient difference energy
and the original first derivative. The latter bound is uniform in the step. -/
theorem difference_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (CoordinatePlane)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    {u : ℕ → CoordinatePlane → ℝ} {f G : CoordinatePlane → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) upperHalfPlane)
    (huL : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 ν).toReal) atTop (𝓝 0))
    (hDu : ∀ n, MemLp (withinPartial (u n) 1) 2 ν) (hG : MemLp G 2 ν)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (u n) 1 x-G x) 2 ν).toReal)
      atTop (𝓝 0)) (h D : ℝ) (hD0 : 0 ≤ D)
    (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x (coordinateAxis 1))^2 ≤ D) :
    let J := fun x ↦ η x^2*difference G h x+
      fderiv ℝ (fun z ↦ η z^2) x (coordinateAxis 1)*difference f h x
    Integrable (fun x ↦ (J x)^2) ν ∧
    (∫ x, (J x)^2 ∂ν) ≤ 2*(∫ x in K, η x^2*(difference G h x)^2 ∂ν)+8*D*(∫ x, (G x)^2 ∂ν) := by
  intro J
  obtain ⟨hs, hb⟩ := HalfSpaceWeakDifferenceBound.integral_sq hu huL hf hv hDu hG hd h
  obtain ⟨hi, _, he⟩ := whole_integral η hη hK hηK (coordinateAxis 1) (difference G h) (difference f h)
    ((memLp hG h).restrict K) (hs.restrict K) D hr hD
  have hlocal : (∫ x in K, (difference f h x)^2 ∂ν) ≤ ∫ x, (G x)^2 ∂ν :=
    (setIntegral_le_integral hs.integrable_sq (Eventually.of_forall (fun x ↦ sq_nonneg _))).trans hb
  exact ⟨hi, he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlocal (by positivity)))⟩


/-- The true nested source pairing has a small principal energy cost and only
first-derivative/load masses as remaining errors. -/
theorem source_bound (η : CoordinatePlane → ℝ) (hη : ContDiff ℝ ∞ η)
    {K : Set (CoordinatePlane)} (hK : IsCompact K) (hηK : tsupport η ⊆ K)
    {u : ℕ → CoordinatePlane → ℝ} {f G R : CoordinatePlane → ℝ}
    (hu : ∀ n, ContDiffOn ℝ 2 (u n) upperHalfPlane)
    (huL : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ u n x-f x) 2 ν).toReal) atTop (𝓝 0))
    (hDu : ∀ n, MemLp (withinPartial (u n) 1) 2 ν) (hG : MemLp G 2 ν)
    (hd : Tendsto (fun n ↦ (eLpNorm (fun x ↦ withinPartial (u n) 1 x-G x) 2 ν).toReal)
      atTop (𝓝 0)) (h D ε : ℝ) (hD0 : 0 ≤ D) (hε : 0 < ε) (hR : MemLp R 2 ν)
    (hr : ∀ x ∈ K, η x^2 ≤ 1) (hD : ∀ x ∈ K, (fderiv ℝ η x (coordinateAxis 1))^2 ≤ D) :
    let V := fun x ↦ (η x)^2 * difference f h x
    Integrable (fun x ↦ difference V (-h) x * R x) ν ∧
    |∫ x, difference V (-h) x * R x ∂ν| ≤
      ε*(2*(∫ x in K, η x^2*(difference G h x)^2 ∂ν)+8*D*(∫ x, (G x)^2 ∂ν)) +
        (4*ε)⁻¹*(∫ x, (R x)^2 ∂ν) := by
  intro V
  have hc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport η) hηK
  have hc2 : HasCompactSupport (fun x ↦ (η x)^2) := by
    have hh := hc.mul_left (f := η)
    change HasCompactSupport (fun x ↦ η x * η x) at hh
    simpa only [pow_two] using hh
  obtain ⟨hi, hb⟩ := HalfSpaceDifferenceSourceBound.energy_test (fun x ↦ (η x)^2)
    ((hη.pow 2).of_le (by norm_num)) hc2 hu huL hf hDu hG hv hd hR h ε hε
  have he := (difference_bound η hη hK hηK (fun n ↦ (hu n).of_le (by norm_num))
    huL hf hv hDu hG hd h D hD0 hr hD).2
  exact ⟨hi, hb.trans (add_le_add (mul_le_mul_of_nonneg_left he hε.le) le_rfl)⟩

end SteklovLean.HalfSpaceCutoffSourceEnergy

/-- info: 'SteklovLean.HalfSpaceCutoffSourceEnergy.off_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffSourceEnergy.off_support

/-- info: 'SteklovLean.HalfSpaceCutoffSourceEnergy.whole_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffSourceEnergy.whole_integral

/-- info: 'SteklovLean.HalfSpaceCutoffSourceEnergy.difference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffSourceEnergy.difference_bound

/-- info: 'SteklovLean.HalfSpaceCutoffSourceEnergy.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.HalfSpaceCutoffSourceEnergy.source_bound
