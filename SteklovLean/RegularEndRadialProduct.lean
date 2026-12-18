module

public import SteklovLean.RegularEndSectionAreaFactor
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Product coordinates for the existing positive end cylinder
Regrouping the strict radial inequalities gives a genuine measurable
equivalence with a radial interval times the angular circle. Its measure
identity is derived from the existing cylinder product measure.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SteklovLean.RegularEndRadialProduct
open HuberOssermanGraphCarrier RegularEndCoordinateGrowth
open RegularEndCoordinateLiteralIntegrability RegularEndGraphAreaTransport

/-- The exact positive logarithmic radial interval of the old cylinder. -/
abbrev RadialDomain (R : ℝ) := Set.Ioi (max (Real.log R) 0)

/-- Ordinary Lebesgue measure on that exact open radial interval. -/
def radialMeasure (R : ℝ) : Measure (RadialDomain R) :=
  Measure.comap (Subtype.val : RadialDomain R → ℝ) volume

local instance (R : ℝ) : LocallyCompactSpace (RadialDomain R) :=
  isOpen_Ioi.locallyCompactSpace

local instance (R : ℝ) : IsFiniteMeasureOnCompacts (radialMeasure R) :=
  IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- The radial measure is sigma finite, as needed for actual Fubini integration. -/
theorem sigmaFinite_radialMeasure (R : ℝ) : SigmaFinite (radialMeasure R) := by
  infer_instance

/-- Regroup the original inequalities without changing any cylinder point. -/
def productEquiv (R : ℝ) : positiveExteriorCylinderDomain R ≃ᵐ
    (RadialDomain R × AddCircle (2 * Real.pi)) where
  toFun p := (⟨p.1.1.1, max_lt_iff.mpr ⟨p.1.1.2, p.2⟩⟩, p.1.2)
  invFun p := ⟨(⟨p.1.1, (max_lt_iff.mp (show max (Real.log R) 0 < p.1.1 from p.1.2)).1⟩,
    p.2), (max_lt_iff.mp (show max (Real.log R) 0 < p.1.1 from p.1.2)).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- The old cylinder measure becomes exactly radial Lebesgue times probability angular Haar. -/
theorem measurePreserving_productEquiv (R : ℝ) :
    MeasurePreserving (productEquiv R) (positiveExteriorCylinderProductMeasure R)
      ((radialMeasure R).prod AddCircle.haarAddCircle) := by
  refine ⟨(productEquiv R).measurable, ?_⟩
  let inc : RadialDomain R × AddCircle (2 * Real.pi) → ℝ × AddCircle (2 * Real.pi) :=
    Prod.map Subtype.val id
  have he : MeasurableEmbedding inc :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id
  let := sigmaFinite_radialMeasure R
  have hrad : MeasurePreserving (Subtype.val : RadialDomain R → ℝ) (radialMeasure R)
      (volume.restrict (Ioi (max (Real.log R) 0))) :=
    measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) measurableSet_Ioi
  have hp : MeasurePreserving inc ((radialMeasure R).prod AddCircle.haarAddCircle)
      ((volume.restrict (Ioi (max (Real.log R) 0))).prod AddCircle.haarAddCircle) :=
    hrad.prod (MeasurePreserving.id AddCircle.haarAddCircle)
  apply he.map_injective
  rw [Measure.map_map he.measurable (productEquiv R).measurable, hp.map_eq]
  have hc : inc ∘ productEquiv R = positiveExteriorCylinderFlatInclusion R := rfl
  rw [hc, map_positiveExteriorCylinderFlatInclusion_productMeasure]
  rw [show (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      AddCircle.haarAddCircle.restrict univ by simp, ← Measure.prod_restrict,
    Measure.restrict_restrict (measurableSet_Ioi.inter measurableSet_Ioi), Measure.restrict_univ]
  congr 1
  congr 1
  ext t
  simp [max_lt_iff, and_comm]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Integrability on the existing cylinder is equivalent to integrability in actual product coordinates. -/
theorem integrable_product_iff (R : ℝ) (u : positiveExteriorCylinderDomain R → V) :
    Integrable (fun p ↦ u ((productEquiv R).symm p))
        ((radialMeasure R).prod AddCircle.haarAddCircle) ↔
      Integrable u (positiveExteriorCylinderProductMeasure R) := by
  have h := (measurePreserving_productEquiv R).integrable_comp_emb
    (productEquiv R).measurableEmbedding (g := fun p ↦ u ((productEquiv R).symm p))
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using h.symm

/-- Exact Bochner transport under the same regrouping, with no integrability premise. -/
theorem integral_product (R : ℝ) (u : positiveExteriorCylinderDomain R → V) :
    (∫ p, u p ∂positiveExteriorCylinderProductMeasure R) =
      ∫ p, u ((productEquiv R).symm p) ∂(radialMeasure R).prod AddCircle.haarAddCircle := by
  have h := (measurePreserving_productEquiv R).integral_comp'
    (fun p ↦ u ((productEquiv R).symm p))
  simpa only [MeasurableEquiv.symm_apply_apply] using h

omit [NormedSpace ℝ V] in
/-- Integrability of the old cylinder function gives almost-everywhere integrability of its slices. -/
theorem integrable_slices (R : ℝ) (u : positiveExteriorCylinderDomain R → V)
    (hu : Integrable u (positiveExteriorCylinderProductMeasure R)) :
    ∀ᵐ t ∂radialMeasure R, Integrable (fun θ ↦ u ((productEquiv R).symm (t, θ)))
      AddCircle.haarAddCircle := by
  let := sigmaFinite_radialMeasure R
  exact ((integrable_product_iff R u).mpr hu).prod_right_ae

/-- Radial Fubini and integrability of the radial integral for the actual old cylinder measure. -/
theorem integral_slices (R : ℝ) (u : positiveExteriorCylinderDomain R → V)
    (hu : Integrable u (positiveExteriorCylinderProductMeasure R)) :
    Integrable (fun t ↦ ∫ θ, u ((productEquiv R).symm (t, θ)) ∂AddCircle.haarAddCircle)
        (radialMeasure R) ∧
      (∫ p, u p ∂positiveExteriorCylinderProductMeasure R) =
        ∫ t, ∫ θ, u ((productEquiv R).symm (t, θ)) ∂AddCircle.haarAddCircle ∂radialMeasure R := by
  have hp := (integrable_product_iff R u).mpr hu
  exact ⟨hp.integral_prod_left, (integral_product R u).trans (MeasureTheory.integral_prod _ hp)⟩

end SteklovLean.RegularEndRadialProduct

/-- info: 'SteklovLean.RegularEndRadialProduct.RadialDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.RadialDomain

/-- info: 'SteklovLean.RegularEndRadialProduct.radialMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.radialMeasure

/-- info: 'SteklovLean.RegularEndRadialProduct.sigmaFinite_radialMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.sigmaFinite_radialMeasure

/-- info: 'SteklovLean.RegularEndRadialProduct.productEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.productEquiv

/-- info: 'SteklovLean.RegularEndRadialProduct.measurePreserving_productEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.measurePreserving_productEquiv

/-- info: 'SteklovLean.RegularEndRadialProduct.integrable_product_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.integrable_product_iff

/-- info: 'SteklovLean.RegularEndRadialProduct.integral_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.integral_product

/-- info: 'SteklovLean.RegularEndRadialProduct.integrable_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.integrable_slices

/-- info: 'SteklovLean.RegularEndRadialProduct.integral_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RegularEndRadialProduct.integral_slices
