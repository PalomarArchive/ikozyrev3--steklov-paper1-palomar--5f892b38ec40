module

public import SteklovLean.RiemannianCoordinateLoadL2
public import SteklovLean.CompactAffineL2Convergence

@[expose] public section

/-! # Centered half-plane L2 reading of intrinsic compact loads -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianCenteredLoadL2

open FullChartAffineWeakJet AffineHaarWeakTransport HalfSpaceW22Extension
open RiemannianChartArea

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦
    TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)

/-- On every compact part of a centered boundary chart, the literal source
`area · indicator S ρ` is L2 for plane Lebesgue measure. -/
theorem on_compact {S : Set M} (hS : IsCompact S) {ρ : M → ℝ}
    (hρ : MemLp ρ 2
      ((Pointwise.riemannianMeasure I (b).addHaar b).restrict S))
    (c : M) (z : E) {K : Set CoordinatePlane} (hK : IsCompact K)
    (hKT : (T z).symm '' K ⊆ (extChartAt I c).target) :
    MemLp (fun x ↦ area I b c
        ((extChartAt I c).symm ((T z).symm x)) *
      (S.indicator ρ) ((extChartAt I c).symm ((T z).symm x)))
      2 (volume.restrict K) := by
  let K' := (T z).symm '' K
  have hK' : IsCompact K' := hK.image (T z).symm.continuous
  have hf := RiemannianCoordinateLoadL2.on_compact
    I (b).addHaar b hS hρ c hK' hKT
  let source := fun y ↦ area I b c ((extChartAt I c).symm y) *
    (S.indicator ρ) ((extChartAt I c).symm y)
  have hh := CompactAffineL2Convergence.raw_on (b).addHaar volume
    (coordinateFrame e) (-coordinateFrame e z) hK'
    (fun _ : E ↦ 1) continuous_const hK.measurableSet
    (fun x hx _ ↦ mem_image_of_mem (T z).symm hx)
    (fun _ : ℕ ↦ hf) hf (by simp)
  simpa only [source, one_mul] using hh.1

end SteklovLean.RiemannianCenteredLoadL2

/-- info: 'SteklovLean.RiemannianCenteredLoadL2.on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredLoadL2.on_compact
