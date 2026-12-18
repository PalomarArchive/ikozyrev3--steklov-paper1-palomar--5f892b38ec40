module

public import SteklovLean.BoundaryNormalizedPrincipalTransport
public import SteklovLean.HalfSpaceLocalFluxDivergence

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators Matrix
namespace SteklovLean.BoundaryNormalizedFluxDivergence
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open HalfSpaceLocalFluxDivergence WholePlaneWeakW22LinearTransport
open ConjugateMetricMatrix BoundaryNormalizedPrincipalTransport

/-- The within derivative follows the actual inverse coordinate change,
including at the boundary of the closed half-plane. -/
theorem withinPartial_comp_linear (L : CoordinatePlane ≃L[ℝ] CoordinatePlane)
    (hL : MapsTo L.symm upperHalfPlane upperHalfPlane)
    {f : CoordinatePlane → ℝ} (hf : ContDiffOn ℝ 1 f upperHalfPlane)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) (i : Fin 2) :
    withinPartial (fun z ↦ f (L.symm z)) i y =
      ∑ k, inverseCoeff L i k * withinPartial f k (L.symm y) := by
  have hd := ((hf.differentiableOn one_ne_zero _ (hL hy)).hasFDerivWithinAt).comp y
    L.symm.hasFDerivAt.hasFDerivWithinAt hL
  have haxis : L.symm (coordinateAxis i) =
      inverseCoeff L i 0 • coordinateAxis 0 + inverseCoeff L i 1 • coordinateAxis 1 := by
    ext k
    fin_cases k <;> simp [inverseCoeff, coordinateAxis]
  have hdf := hd.fderivWithin (uniqueDiffOn_upper y hy)
  simp only [Function.comp_def] at hdf
  rw [withinPartial, hdf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, haxis,
    map_add, map_smul, smul_eq_mul, withinPartial, Fin.sum_univ_two]

/-- Constant matrix congruence commutes with each within derivative;
no coefficient-derivative term is dropped. -/
theorem withinPartial_normalizedMatrix (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ k l, ContDiffOn ℝ 1 (A k l) upperHalfPlane)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) (i j r : Fin 2) :
    withinPartial (fun z ↦ boundaryNormalizedMatrix A₀ (fun k l ↦ A k l z) i j) r y =
      boundaryNormalizedMatrix A₀ (fun k l ↦ withinPartial (A k l) r y) i j := by
  let B := boundaryNormalizer A₀
  have hd (k l : Fin 2) := (hA k l).differentiableOn one_ne_zero y hy |>.hasFDerivWithinAt
  have hs := (HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun l _ ↦
    (HasFDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ ↦
      (hd k l).const_mul (B i k))).mul_const (B j l))).const_mul (A₀ 0 0)⁻¹
  have he := congrArg (fun D : CoordinatePlane →L[ℝ] ℝ ↦ D (coordinateAxis r))
    (hs.fderivWithin (uniqueDiffOn_upper y hy))
  simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul] at he
  simpa only [withinPartial, boundaryNormalizedMatrix, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, B, mul_comm] using he

/-- Exact cancellation of the forward coefficient and inverse first-slot
matrices in the drift, with the derivative direction transformed as well. -/
theorem drift_contract (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (h00 : A₀ 0 0 ≠ 0)
    (D : Fin 2 → Fin 2 → Fin 2 → ℝ) (J : Fin 2 → ℝ) :
    let L := (boundaryNormalizerLinearEquiv A₀ h00).toContinuousLinearEquiv
    (∑ i, ∑ j,
      boundaryNormalizedMatrix A₀ (fun k l ↦ ∑ r, inverseCoeff L i r * D k l r) i j *
        (∑ k, inverseCoeff L j k * J k)) =
      (A₀ 0 0)⁻¹ * ∑ i, ∑ j, D i j i * J j := by
  dsimp [boundaryNormalizedMatrix, inverseCoeff]
  simp [boundaryNormalizerLinearEquiv, boundaryNormalizer, conjugateRows,
    Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, coordinateAxis]
  field_simp
  ring

/-- The FULL coefficient-weighted divergence, including its drift, is
transported with the exact inverse frozen normal entry. Ordered Hessian
slots are retained; neither coefficient nor Hessian symmetry is assumed. -/
theorem divergence_transport (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (h00 : A₀ 0 0 ≠ 0)
    (A : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) upperHalfPlane)
    (J : Fin 2 → CoordinatePlane → ℝ) (H : Fin 2 → Fin 2 → CoordinatePlane → ℝ)
    {y : CoordinatePlane} (hy : y ∈ upperHalfPlane) :
    let L := (boundaryNormalizerLinearEquiv A₀ h00).toContinuousLinearEquiv
    let B := fun i j z ↦ boundaryNormalizedMatrix A₀ (fun k l ↦ A k l (L.symm z)) i j
    let q := fun i z ↦ ∑ k, inverseCoeff L i k * J k (L.symm z)
    let h := fun i j z ↦ transformedSecondValue L (fun k l ↦ H k l (L.symm z)) i j
    divergence B q h y = (A₀ 0 0)⁻¹ * divergence A J H (L.symm y) := by
  intro L B q h
  have hL : MapsTo L.symm upperHalfPlane upperHalfPlane := by
    intro z hz
    change 0 ≤ L.symm z 0
    change 0 ≤ z 0 at hz
    simpa [L, boundaryNormalizerLinearEquiv] using hz
  have hcomp (k l : Fin 2) : ContDiffOn ℝ 1 (fun z ↦ A k l (L.symm z)) upperHalfPlane :=
    (hA k l).comp L.symm.contDiff.contDiffOn hL
  have hd (i j r : Fin 2) : withinPartial (B i j) r y =
      boundaryNormalizedMatrix A₀
        (fun k l ↦ ∑ a, inverseCoeff L r a * withinPartial (A k l) a (L.symm y)) i j := by
    rw [show B i j = fun z ↦ boundaryNormalizedMatrix A₀ (fun k l ↦ A k l (L.symm z)) i j from rfl,
      withinPartial_normalizedMatrix A₀ _ hcomp hy]
    congr 2
    funext k l
    exact withinPartial_comp_linear L hL (hA k l) hy r
  have hp := boundaryNormalized_contract_transformed A₀ (fun i j ↦ A i j (L.symm y)) h00
    (fun i j ↦ H j i (L.symm y))
  have hswap (i j : Fin 2) :
      transformedSecondValue L (fun k l ↦ H l k (L.symm y)) i j = h j i y := by
    dsimp only [transformedSecondValue, h]
    ring
  change (∑ ij : Fin 2 × Fin 2,
      boundaryNormalizedMatrix A₀ (fun k l ↦ A k l (L.symm y)) ij.1 ij.2 *
        transformedSecondValue L (fun i j ↦ H j i (L.symm y)) ij.1 ij.2) = _ at hp
  simp only [Fintype.sum_prod_type, hswap] at hp
  have hdrift := drift_contract A₀ h00 (fun i j k ↦ withinPartial (A i j) k (L.symm y))
    (fun j ↦ J j (L.symm y))
  change (∑ i, ∑ j,
      boundaryNormalizedMatrix A₀ (fun k l ↦ ∑ r, inverseCoeff L i r * withinPartial (A k l) r (L.symm y)) i j *
        q j y) = _ at hdrift
  simp only [divergence, Finset.sum_add_distrib]
  simp_rw [hd]
  rw [hdrift]
  change (∑ i, ∑ j, B i j y * h j i y) + _ = _
  rw [show (∑ i, ∑ j, B i j y * h j i y) =
      (A₀ 0 0)⁻¹ * ∑ i, ∑ j, A i j (L.symm y) * H j i (L.symm y) from hp]
  ring

end SteklovLean.BoundaryNormalizedFluxDivergence

/-- info: 'SteklovLean.BoundaryNormalizedFluxDivergence.withinPartial_comp_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalizedFluxDivergence.withinPartial_comp_linear

/-- info: 'SteklovLean.BoundaryNormalizedFluxDivergence.withinPartial_normalizedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalizedFluxDivergence.withinPartial_normalizedMatrix

/-- info: 'SteklovLean.BoundaryNormalizedFluxDivergence.drift_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalizedFluxDivergence.drift_contract

/-- info: 'SteklovLean.BoundaryNormalizedFluxDivergence.divergence_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryNormalizedFluxDivergence.divergence_transport
