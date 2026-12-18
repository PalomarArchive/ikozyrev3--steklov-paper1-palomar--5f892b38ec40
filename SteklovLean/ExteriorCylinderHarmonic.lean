module

public import SteklovLean.ExteriorCylinderCover
public import SteklovLean.LaplacianComposition

@[expose] public section

/-! # Harmonicity on the genuine periodic cylinder

The exponential covering is used literally. The full half-cylinder is the
preimage of the entire exterior disk; no global inverse angle is asserted.
-/
noncomputable section
open Set Filter InnerProductSpace
open scoped ContDiff Topology Laplacian
namespace SteklovLean.ExteriorCylinderHarmonic
open ExteriorCylinderCover ExteriorPunctureChart HuberOssermanBridge RegularEndGraph

private theorem baseComplex_symm_eq (z : ℂ) :
    baseComplex.symm z = WithLp.toLp 2 (z.re, z.im) := by
  change Complex.isometryOfOrthonormal polarCoordinateOrthonormalBasis z = _
  rw [Complex.isometryOfOrthonormal_apply, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one]
  apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
  simp

private theorem poleBase_complex (z : ℂ) :
    poleBase (baseComplex.symm z) = baseComplex.symm (Complex.exp z) := by
  rw [baseComplex_symm_eq]
  dsimp only [poleBase, WithLp.ofLp_toLp, cylinderPoleCoordUncurried, cylinderPoleCoord]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- Exact Laplacian transformation for the literal pole covering of the true
Euclidean plane. Only C2 regularity near the image is needed. -/
theorem laplacian_pole {f : WithLp 2 (ℝ × ℝ) → ℝ} {p : WithLp 2 (ℝ × ℝ)}
    (hf : ContDiffAt ℝ 2 f (poleBase p)) :
    (Δ (f ∘ poleBase)) p = Real.exp (2 * (WithLp.ofLp p).1) * (Δ f) (poleBase p) := by
  let z := baseComplex p
  have hp : baseComplex.symm z = p := baseComplex.symm_apply_apply p
  have hmap : baseComplex.symm (Complex.exp z) = poleBase p := by
    rw [← poleBase_complex, hp]
  have hf' : ContDiffAt ℝ 2 (f ∘ baseComplex.symm) (Complex.exp z) := by
    exact (hmap ▸ hf).comp _ baseComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have heq : (f ∘ poleBase) ∘ baseComplex.symm = (f ∘ baseComplex.symm) ∘ Complex.exp := by
    funext w
    exact congrArg f (poleBase_complex w)
  have h := LaplacianComposition.laplacian_isometry baseComplex.symm (f ∘ poleBase) z
  rw [hp, heq] at h
  rw [← h, LaplacianComposition.laplacian_analytic hf' (analyticAt_cexp),
    Complex.deriv_exp, LaplacianComposition.laplacian_isometry, hmap]
  have hn : ‖Complex.exp z‖ = Real.exp (WithLp.ofLp p).1 := by
    rw [← baseComplex.symm.norm_map (Complex.exp z), hmap, norm_poleBase]
  rw [hn, pow_two, ← Real.exp_add, two_mul]

/-- The domain of the covering is exactly the whole cylinder tail. -/
theorem preimage_exterior {T : ℝ} (hT : 0 < T) :
    poleBase ⁻¹' {y | T < ‖y‖} = {p | Real.log T < (WithLp.ofLp p).1} := by
  ext p
  change T < ‖poleBase p‖ ↔ _
  rw [norm_poleBase, ← Real.log_lt_iff_lt_exp hT]
  rfl

/-- The same scalar remains classically harmonic throughout the covering
preimage, with the genuine Mathlib harmonicity predicate. -/
theorem harmonicOnNhd_pole {f : WithLp 2 (ℝ × ℝ) → ℝ} {U : Set (WithLp 2 (ℝ × ℝ))}
    (hf : HarmonicOnNhd f U) : HarmonicOnNhd (f ∘ poleBase) (poleBase ⁻¹' U) := by
  intro p hp
  have h := hf (poleBase p) hp
  refine ⟨h.1.comp p (contDiff_poleBase.of_le (by norm_num)).contDiffAt, ?_⟩
  have hh := contDiff_poleBase.continuous.continuousAt.preimage_mem_nhds h.eventually
  filter_upwards [hh] with q hq
  change HarmonicAt f (poleBase q) at hq
  simp only [laplacian_pole hq.1, hq.2.self_of_nhds, Pi.zero_apply, mul_zero]

/-- Vanishing of the actual scalar Laplacian is equivalent on the entire
exterior disk and its entire cylinder cover. Surjectivity, not a global inverse
angle, proves the reverse implication. -/
theorem laplacian_zero_iff {f : WithLp 2 (ℝ × ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 f {y | T < ‖y‖}) :
    (∀ p : WithLp 2 (ℝ × ℝ), Real.log T < (WithLp.ofLp p).1 → (Δ (f ∘ poleBase)) p = 0) ↔
      ∀ y : WithLp 2 (ℝ × ℝ), T < ‖y‖ → (Δ f) y = 0 := by
  have hU : IsOpen {y : WithLp 2 (ℝ × ℝ) | T < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hmem {p : WithLp 2 (ℝ × ℝ)} (hp : Real.log T < (WithLp.ofLp p).1) :
      poleBase p ∈ {y | T < ‖y‖} := by
    change p ∈ {p | Real.log T < (WithLp.ofLp p).1} at hp
    rw [← preimage_exterior hT] at hp
    exact hp
  constructor
  · intro h y hy
    obtain ⟨p, hp, ht⟩ := exists_poleBase (norm_pos_iff.mp (hT.trans hy))
    have hpt : Real.log T < (WithLp.ofLp p).1 := by
      rw [ht]
      exact Real.strictMonoOn_log hT (hT.trans hy) hy
    have heq := laplacian_pole (hf.contDiffAt (hU.mem_nhds (hmem hpt)))
    rw [h p hpt, hp] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (Real.exp_ne_zero _)
  · intro h p hp
    rw [laplacian_pole (hf.contDiffAt (hU.mem_nhds (hmem hp))), h _ (hmem hp), mul_zero]

/-- Classical harmonicity on the whole exterior and on the full periodic
cylinder is equivalent for the original C2 scalar. -/
theorem harmonic_exterior_iff {f : WithLp 2 (ℝ × ℝ) → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContDiffOn ℝ 2 f {y | T < ‖y‖}) :
    HarmonicOnNhd f {y | T < ‖y‖} ↔
      HarmonicOnNhd (f ∘ poleBase) {p | Real.log T < (WithLp.ofLp p).1} := by
  constructor
  · intro h
    simpa only [preimage_exterior hT] using harmonicOnNhd_pole h
  · intro h
    have hz := (laplacian_zero_iff hT hf).mp (fun p hp ↦ (h p hp).2.self_of_nhds)
    have hU : IsOpen {y : WithLp 2 (ℝ × ℝ) | T < ‖y‖} := isOpen_lt continuous_const continuous_norm
    intro y hy
    refine ⟨hf.contDiffAt (hU.mem_nhds hy), ?_⟩
    filter_upwards [hU.mem_nhds hy] with x hx
    exact hz x hx

/-- The true cylinder Laplacian is exactly the sum of the height and angle
second derivatives in the actual orthonormal coordinate directions. -/
theorem cylinder_laplacian (v : WithLp 2 (ℝ × ℝ) → ℝ) (p : WithLp 2 (ℝ × ℝ)) :
    (Δ v) p =
      fderiv ℝ (fderiv ℝ v) p (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (1, 0)) +
        fderiv ℝ (fderiv ℝ v) p (WithLp.toLp 2 (0, 1)) (WithLp.toLp 2 (0, 1)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v polarCoordinateOrthonormalBasis]
  simp only [Fin.sum_univ_two, polarCoordinateOrthonormalBasis_zero,
    polarCoordinateOrthonormalBasis_one, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Angular periodicity holds for every literal scalar pullback, independently
of harmonicity. -/
theorem scalar_periodic (f : WithLp 2 (ℝ × ℝ) → ℝ) (t : ℝ) :
    Function.Periodic (fun θ ↦ f (poleBase (WithLp.toLp 2 (t, θ)))) (2 * Real.pi) := by
  intro θ
  dsimp only [poleBase, WithLp.ofLp_toLp, cylinderPoleCoordUncurried]
  rw [cylinderPoleCoord_add_two_pi]

/-- The cylinder parameterizes the entire source of the given exterior
chart, on any actual physical space. -/
theorem cover_image {M : Type*} [TopologicalSpace M]
    (c : OpenPartialHomeomorph M (WithLp 2 (ℝ × ℝ))) {T : ℝ} (hT : 0 < T)
    (hc : c.target = {y | T < ‖y‖}) :
    (c.symm ∘ poleBase) '' {p | Real.log T < (WithLp.ofLp p).1} = c.source := by
  apply Set.Subset.antisymm
  · rintro q ⟨p, hp, rfl⟩
    apply c.symm.map_source
    change poleBase p ∈ c.target
    rw [hc, ← Set.mem_preimage, preimage_exterior hT]
    exact hp
  · intro q hq
    have htarget := c.map_source hq
    rw [hc] at htarget
    obtain ⟨p, hp, ht⟩ := exists_poleBase (norm_pos_iff.mp (hT.trans htarget))
    refine ⟨p, ?_, ?_⟩
    · change Real.log T < (WithLp.ofLp p).1
      rw [ht]
      exact Real.strictMonoOn_log hT (hT.trans htarget) htarget
    · change c.symm (poleBase p) = q
      rw [hp, c.left_inv hq]

end SteklovLean.ExteriorCylinderHarmonic

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.laplacian_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.laplacian_pole

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.preimage_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.preimage_exterior

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.harmonicOnNhd_pole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.harmonicOnNhd_pole

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.laplacian_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.laplacian_zero_iff

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.harmonic_exterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.harmonic_exterior_iff

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.cylinder_laplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.cylinder_laplacian

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.scalar_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.scalar_periodic

/-- info: 'SteklovLean.ExteriorCylinderHarmonic.cover_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ExteriorCylinderHarmonic.cover_image
