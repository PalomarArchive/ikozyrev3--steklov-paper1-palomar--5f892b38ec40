module

public import SteklovLean.FraserSargentBoundaryMeasureTransport
public import SteklovLean.L2MeasurableEmbeddingEquiv

@[expose] public section

/-! # Two-sided physical L2 transport along the actual boundary circle -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set MeasureTheory Manifold Function
open scoped Manifold Topology ENNReal
namespace SteklovLean.FraserSargentBoundaryL2Equiv
open FraserSargentProperEmbedding FraserSargentHalfCylinderCharts
open FraserSargentPhysicalBoundaryL2 FraserSargentBoundaryMeasureTransport

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def circleMeasure (k l : ℕ) (s T : ℝ) : Measure (AddCircle (2*Real.pi)) :=
  ENNReal.ofReal (Real.sqrt (FraserSargentParametrization.metricFactor k l s T)) • volume

/-- The actual boundary inclusion is a measurable embedding, so extending
representatives off the boundary proves onto L2 pullback. -/
theorem boundaryInclusion_measurableEmbedding (T : ℝ) :
    MeasurableEmbedding (boundaryInclusion T) := by
  have hinj : Injective (boundaryInclusion T) := by
    intro a b hab
    exact congrArg Prod.snd hab
  exact ((boundaryInclusion_continuous T).isClosedEmbedding hinj).measurableEmbedding

/-- The angular projection preserves the scaled circle measure, with respect
to the canonical physical boundary measure. -/
theorem angle_measurePreserving (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    MeasurePreserving (Prod.snd : HalfCylinder T → AddCircle (2*Real.pi))
      (boundaryMeasure k l s T hk hl hs) (circleMeasure k l s T) := by
  refine ⟨measurable_snd, ?_⟩
  rw [boundaryMeasure_eq k l s T hk hl hs, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_map measurable_snd (boundaryInclusion_continuous T).measurable]
  change _ • Measure.map id volume = _ • volume
  rw [Measure.map_id]

/-- Projection followed by inclusion is the identity on the actual physical
boundary, hence almost everywhere for its canonical metric measure. -/
theorem inclusion_angle_ae (k l : ℕ) (s T : ℝ)
    (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    (boundaryInclusion T ∘ Prod.snd) =ᵐ[boundaryMeasure k l s T hk hl hs] id := by
  filter_upwards [boundaryMeasure_ae_mem k l s T hk hl hs] with q hq
  rw [← range_boundaryInclusion] at hq
  obtain ⟨θ, rfl⟩ := hq
  rfl

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Onto isometry, over real or complex scalars, retaining the actual metric
measure and its exact circle scaling. -/
def equiv (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0) :
    Lp E 2 (boundaryMeasure k l s T hk hl hs) ≃ₗᵢ[𝕜] Lp E 2 (circleMeasure k l s T) :=
  L2MeasurableEmbeddingEquiv.equiv (boundaryInclusion_measurableEmbedding T)
    (boundaryInclusion_measurePreserving k l s T hk hl hs)

/-- The forward map is literal boundary restriction on representatives. -/
theorem equiv_ae (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (u : Lp E 2 (boundaryMeasure k l s T hk hl hs)) :
    (equiv (𝕜 := 𝕜) k l s T hk hl hs u : AddCircle (2*Real.pi) → E) =ᵐ[circleMeasure k l s T]
      (u : HalfCylinder T → E) ∘ boundaryInclusion T :=
  L2MeasurableEmbeddingEquiv.equiv_ae _ _ u

/-- The inverse is the actual angular extension almost everywhere; no
surjectivity of the point inclusion is claimed. -/
theorem equiv_symm_ae (k l : ℕ) (s T : ℝ) (hk : k ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (v : Lp E 2 (circleMeasure k l s T)) :
    ((equiv (𝕜 := 𝕜) k l s T hk hl hs).symm v : HalfCylinder T → E) =ᵐ[
      boundaryMeasure k l s T hk hl hs] (v : AddCircle (2*Real.pi) → E) ∘ Prod.snd := by
  let u := Lp.compMeasurePreserving Prod.snd (angle_measurePreserving k l s T hk hl hs) v
  have hu : equiv (𝕜 := 𝕜) k l s T hk hl hs u = v := by
    apply Lp.ext
    have h1 := equiv_ae (𝕜 := 𝕜) k l s T hk hl hs u
    have h2 := (boundaryInclusion_measurePreserving k l s T hk hl hs).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving v (angle_measurePreserving k l s T hk hl hs))
    exact h1.trans h2
  have he : (equiv (𝕜 := 𝕜) k l s T hk hl hs).symm v = u := by
    rw [← hu, LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  exact Lp.coeFn_compMeasurePreserving v (angle_measurePreserving k l s T hk hl hs)

end SteklovLean.FraserSargentBoundaryL2Equiv

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.boundaryInclusion_measurableEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.boundaryInclusion_measurableEmbedding

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.angle_measurePreserving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.angle_measurePreserving

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.inclusion_angle_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.inclusion_angle_ae

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.equiv

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.equiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.equiv_ae

/-- info: 'SteklovLean.FraserSargentBoundaryL2Equiv.equiv_symm_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FraserSargentBoundaryL2Equiv.equiv_symm_ae
