module

public import SteklovLean.BoundaryMatrixGreenTransport
public import SteklovLean.HalfSpaceCutoffFirstMass
public import SteklovLean.HalfSpaceRellichCoordinates

@[expose] public section

/-! # First-mass estimates for a constant boundary normalizer
This is the constant-matrix content of `FullChartNormalizedFirstMass`.
The cutoff estimate uses the existing geometric-free Leibniz and compact
mass lemmas; all constants precede the raw fields and outer cutoff.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix ENNReal
namespace SteklovLean.BoundaryMatrixFirstMass
open HalfSpaceSmoothGreenWitness HalfSpaceProductGreen HalfSpaceRellichCoordinates
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceGreenMultiplier
open AffineHaarWeakTransport WholePlaneWeakW22LinearTransport BoundaryMatrixGreenTransport
variable (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (h₀ : 0 < A₀ 0 0)
local notation "ν" => volume.restrict upperHalfPlane

/-- Exact bulk change of variables for each first slot, retaining the
inverse-coordinate covector coefficients and the inverse Haar factor. -/
theorem normalized_first_integral_sq (J : Fin 2 → CoordinatePlane → ℝ) (i : Fin 2) :
    (∫ z, (normalizedUpperFirst A₀ h₀ J i (cle.symm z))^2
      ∂(volume.restrict productUpperHalfPlane)) =
      (haarFactor (volume : Measure CoordinatePlane) volume (boundaryNormalizerEquiv A₀ h₀)).toReal⁻¹ *
        ∫ x in upperHalfPlane,
          (inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 0 * J 0 x +
            inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 1 * J 1 x)^2 := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let q := fun x ↦ inverseCoeff L i 0 * J 0 x + inverseCoeff L i 1 * J 1 x
  have himage : affine L 0 '' upperHalfPlane = upperHalfPlane := by
    calc
      _ = L '' upperHalfPlane := by
        apply Set.image_congr
        intro x _
        simp only [affine_apply, add_zero]
      _ = _ := boundaryNormalizerEquiv_image_upperHalfPlane A₀ h₀
  have ht := (AffineRestrictedIntegration.integrable_integral volume volume L 0 upperHalfPlane
    (fun x ↦ (q x)^2)).2
  rw [himage] at ht
  have hj : (haarFactor (volume : Measure CoordinatePlane) volume L).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨(haarFactor_pos _ _ _).ne', haarFactor_ne_top _ _ _⟩
  have hmp := MeasurePreserving.symm cle.toHomeomorph.toMeasurableEquiv
    measurePreserving_cle_restrict_upper
  have hp : (∫ z, (normalizedUpperFirst A₀ h₀ J i (cle.symm z))^2
      ∂(volume.restrict productUpperHalfPlane)) =
      ∫ y in upperHalfPlane, (normalizedUpperFirst A₀ h₀ J i y)^2 :=
    hmp.integral_comp cle.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun y ↦ (normalizedUpperFirst A₀ h₀ J i y)^2)
  rw [hp]
  change (∫ y in upperHalfPlane, (q ((affine L 0).symm y))^2) =
    (haarFactor (volume : Measure CoordinatePlane) volume L).toReal⁻¹ * ∫ x in upperHalfPlane, (q x)^2
  rw [ht]
  field_simp [hj]

/-- A fixed factor for the sum of the two normalized first masses. -/
def firstFactor : ℝ :=
  (haarFactor (volume : Measure CoordinatePlane) volume (boundaryNormalizerEquiv A₀ h₀)).toReal⁻¹ *
    ∑ i, ((inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 0)^2 +
      (inverseCoeff (boundaryNormalizerEquiv A₀ h₀) i 1)^2)

theorem firstFactor_nonneg : 0 ≤ firstFactor A₀ h₀ := by
  unfold firstFactor
  positivity

/-- The frozen coordinate change bounds both actual first masses by those
of the SAME original pair, with all integrability facts retained. -/
theorem normalized_mass_memLp_le (J : Fin 2 → CoordinatePlane → ℝ)
    (hJ : ∀ i, MemLp (J i) 2 ν) :
    (∀ i, MemLp (normalizedUpperFirst A₀ h₀ J i ∘ cle.symm) 2
      (volume.restrict productUpperHalfPlane)) ∧
    (∑ i, ∫ z, (normalizedUpperFirst A₀ h₀ J i (cle.symm z))^2
      ∂(volume.restrict productUpperHalfPlane)) ≤
      firstFactor A₀ h₀ * ∑ i, ∫ x, (J i x)^2 ∂ν := by
  let L := boundaryNormalizerEquiv A₀ h₀
  let c := fun i ↦ (inverseCoeff L i 0)^2 + (inverseCoeff L i 1)^2
  let m := (∫ x, (J 0 x)^2 ∂ν) + ∫ x, (J 1 x)^2 ∂ν
  have hslot (i : Fin 2) :
      (∫ z, (normalizedUpperFirst A₀ h₀ J i (cle.symm z))^2
        ∂(volume.restrict productUpperHalfPlane)) ≤
      (haarFactor (volume : Measure CoordinatePlane) volume L).toReal⁻¹ * (c i * m) := by
    rw [normalized_first_integral_sq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hq := ((hJ 0).const_mul (inverseCoeff L i 0)).add ((hJ 1).const_mul (inverseCoeff L i 1))
    have hm := ((hJ 0).integrable_sq.add (hJ 1).integrable_sq).const_mul (c i)
    have hp : ∀ᵐ x ∂ν,
        (inverseCoeff L i 0 * J 0 x + inverseCoeff L i 1 * J 1 x)^2 ≤
          c i * ((J 0 x)^2 + (J 1 x)^2) := .of_forall fun x ↦ by
      dsimp [c]
      nlinarith [sq_nonneg (inverseCoeff L i 0 * J 1 x - inverseCoeff L i 1 * J 0 x)]
    have hi := integral_mono_ae hq.integrable_sq hm hp
    simp only [Pi.add_apply] at hi
    rw [integral_const_mul, integral_add (hJ 0).integrable_sq (hJ 1).integrable_sq] at hi
    exact hi
  have hmp := MeasurePreserving.symm cle.toHomeomorph.toMeasurableEquiv
    measurePreserving_cle_restrict_upper
  have hnorm (i : Fin 2) : MemLp (normalizedUpperFirst A₀ h₀ J i) 2 ν := by
    have himage : affine L 0 '' upperHalfPlane = upperHalfPlane := by
      calc
        _ = L '' upperHalfPlane := by
          apply Set.image_congr
          intro x _
          simp only [affine_apply, add_zero]
        _ = _ := boundaryNormalizerEquiv_image_upperHalfPlane A₀ h₀
    have hcomp (k : Fin 2) := (AffineRestrictedIntegration.memLp volume volume L 0 upperHalfPlane
      (J k) 2).mp (hJ k)
    simp only [himage] at hcomp
    exact ((hcomp 0).const_mul (inverseCoeff L i 0)).add ((hcomp 1).const_mul (inverseCoeff L i 1))
  refine ⟨fun i ↦ (hnorm i).comp_measurePreserving hmp, ?_⟩
  calc
    _ ≤ ∑ i, (haarFactor (volume : Measure CoordinatePlane) volume L).toReal⁻¹ * (c i * m) :=
      Finset.sum_le_sum fun i _ ↦ hslot i
    _ = _ := by
      simp only [firstFactor, L, c, m, Fin.sum_univ_two]
      ring

/-- A constant fixed by the inner cutoff and frozen geometry controls both
normalized nested first fields for every raw scalar/first pair. The outer
cutoff disappears by its germ on the inner support, using the old Leibniz
formula. No Green witness, Hessian or load-dependent constant is required. -/
theorem exists_cutoff_bound (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (χ : CoordinatePlane → ℝ),
      (∀ x ∈ tsupport a, χ =ᶠ[𝓝 x] fun _ ↦ 1) →
      ∀ (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ),
      MemLp v 2 ((ν).restrict (tsupport a)) →
      (∀ i, MemLp (J i) 2 ((ν).restrict (tsupport a))) →
      let v₀ := fun x ↦ χ x * v x
      let J₀ := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
      (∀ i, MemLp (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i ∘ cle.symm) 2
        (volume.restrict productUpperHalfPlane)) ∧
      (∑ i, ∫ z, (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i (cle.symm z))^2
        ∂(volume.restrict productUpperHalfPlane)) ≤
        C₂ * ((∫ x in tsupport a, (v x)^2 ∂ν) + ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν) := by
  obtain ⟨Ca, hCa, hcut⟩ := HalfSpaceCutoffFirstMass.exists_uniform_bound a ha hc
  refine ⟨firstFactor A₀ h₀ * Ca, mul_nonneg (firstFactor_nonneg A₀ h₀) hCa, ?_⟩
  intro χ hχ v J hv hJ v₀ J₀
  have he : mulFirst a v₀ J₀ = mulFirst a v J := HalfSpaceCutoffFirstMass.nested_first_eq χ a v J hχ
  rw [he]
  obtain ⟨hL, hb⟩ := hcut v J hv hJ
  obtain ⟨hnL, hnb⟩ := normalized_mass_memLp_le A₀ h₀ (mulFirst a v J) hL
  refine ⟨hnL, hnb.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (firstFactor_nonneg A₀ h₀)

/-- The same bound in the coordinate-plane presentation used by the
intrinsic weak Rellich theorem. The product-coordinate map preserves measure. -/
theorem exists_cutoff_bound_upper (a : CoordinatePlane → ℝ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (χ : CoordinatePlane → ℝ),
      (∀ x ∈ tsupport a, χ =ᶠ[𝓝 x] fun _ ↦ 1) →
      ∀ (v : CoordinatePlane → ℝ) (J : Fin 2 → CoordinatePlane → ℝ),
      MemLp v 2 ((ν).restrict (tsupport a)) →
      (∀ i, MemLp (J i) 2 ((ν).restrict (tsupport a))) →
      let v₀ := fun x ↦ χ x * v x
      let J₀ := fun i ↦ LocalWeakSecondCutoff.first χ v (J i) (coordinateAxis i)
      (∀ i, MemLp (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i) 2 ν) ∧
      (∑ i, ∫ x, (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i x)^2 ∂ν) ≤
        C₂ * ((∫ x in tsupport a, (v x)^2 ∂ν) + ∑ i, ∫ x in tsupport a, (J i x)^2 ∂ν) := by
  obtain ⟨C₂, hC₂, hb⟩ := exists_cutoff_bound A₀ h₀ a ha hc
  refine ⟨C₂, hC₂, ?_⟩
  intro χ hχ v J hv hJ v₀ J₀
  obtain ⟨hm, hi⟩ := hb χ hχ v J hv hJ
  have hupper (i : Fin 2) : MemLp (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i) 2 ν := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      (hm i).comp_measurePreserving measurePreserving_cle_restrict_upper
  refine ⟨hupper, ?_⟩
  have he (i : Fin 2) : (∫ z, (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i (cle.symm z))^2
      ∂(volume.restrict productUpperHalfPlane)) =
      ∫ x, (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i x)^2 ∂ν :=
    measurePreserving_cle_symm_restrict_upper.integral_comp
      cle.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ (normalizedUpperFirst A₀ h₀ (mulFirst a v₀ J₀) i x)^2)
  dsimp only [v₀, J₀] at he
  simpa only [he, v₀, J₀] using hi

end SteklovLean.BoundaryMatrixFirstMass

/-- info: 'SteklovLean.BoundaryMatrixFirstMass.normalized_first_integral_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixFirstMass.normalized_first_integral_sq

/-- info: 'SteklovLean.BoundaryMatrixFirstMass.firstFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixFirstMass.firstFactor_nonneg

/-- info: 'SteklovLean.BoundaryMatrixFirstMass.normalized_mass_memLp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixFirstMass.normalized_mass_memLp_le

/-- info: 'SteklovLean.BoundaryMatrixFirstMass.exists_cutoff_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixFirstMass.exists_cutoff_bound


/-- info: 'SteklovLean.BoundaryMatrixFirstMass.exists_cutoff_bound_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryMatrixFirstMass.exists_cutoff_bound_upper
