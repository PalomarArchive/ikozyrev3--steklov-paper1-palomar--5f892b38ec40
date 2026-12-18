module

public import SteklovLean.PhysicalSmoothL2

@[expose] public section

/-! # Coordinate-smooth boundary functions and globally smooth L² representatives -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.ConformalSmoothL2Range
open ConformalSmoothHarmonicSpace
open ConformalSmoothBoundaryData ConformalSmoothBoundaryL2 ConformalDirichletModelTransport
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
    (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
  (hb : IsCompact ((𝓡∂ 2).boundary M))

/-- The two independently defined smooth carriers agree, using constructed
smooth extensions and the actual physical length measure. -/
theorem eq_range :
    PhysicalSmoothL2.submodule (𝓡∂ 2) (ConformalBoundaryMeasure.measure g hb) =
      LinearMap.range (toL2 g hb) := by
  apply le_antisymm
  · rintro x ⟨F, hF, hx⟩
    let f : smoothBoundaryData (M := M) :=
      ⟨boundaryRestriction (𝓡∂ 2) F, boundaryRestriction_mem hF⟩
    refine ⟨f, Lp.ext ?_⟩
    filter_upwards [toL2_ae g hb f, hx, ConformalBoundaryMeasure.ae_mem_boundary g hb]
      with q hf hqx hq
    exact hf.trans ((zeroExtension_at_boundary f.1 ⟨q, hq⟩).trans hqx.symm)
  · rintro _ ⟨f, rfl⟩
    obtain ⟨F, hF, hFb⟩ := exists_extension f
    exact ⟨F, hF, (toL2_ae g hb f).trans
      ((ConformalBoundaryMeasure.ae_mem_boundary g hb).mono (fun q hq ↦ (hFb hq).symm))⟩

end SteklovLean.ConformalSmoothL2Range

/-- info: 'SteklovLean.ConformalSmoothL2Range.eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalSmoothL2Range.eq_range
