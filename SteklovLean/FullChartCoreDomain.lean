module

public import SteklovLean.FullChartC1FluxCoefficients
public import SteklovLean.ImmersionChartFluxCalculus

@[expose] public section

/-! # The actual open unit-cutoff domain in the centered boundary chart
This is an open set in the whole coordinate plane and contains the chart
readings of the original patch core. In the physical half-plane it lies in
the original chart buffer. Metric coefficients and their derivatives there
are the original unlocalized ones.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal
namespace SteklovLean.FullChartCoreDomain
open BoundaryInteriorAtlas FullChartFiniteBoundaryCover FullChartAffineWeakJet
open AffineHaarWeakTransport FullChartC1FluxCoefficients FullChartBoundaryPullbackApprox
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
open ImmersionCoordinates ImmersionFluxDerivatives ClosableManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (C : CountableChartCover (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))
  (P : Patch ((𝓡∂ 2).transContinuousLinearEquiv e) C)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e P.modelPoint)
local notation "c" => C.centres P.chartIndex

/-- The actual open set on which the original patch cutoff has germ one. -/
def domain : Set CoordinatePlane := (T).symm ⁻¹' interior {z : E | P.cutoff z = 1}

theorem mem_domain_iff {y : CoordinatePlane} :
    y ∈ domain e C P ↔ P.cutoff =ᶠ[𝓝 ((T).symm y)] 1 := by
  rw [domain, mem_preimage, mem_interior_iff_mem_nhds]
  rfl

theorem isOpen_domain : IsOpen (domain e C P) := isOpen_interior.preimage (T).symm.continuous

/-- Every physical core point is read in this actual open domain. -/
theorem reading_mem_domain {p : M} (hp : p ∈ P.core) :
    T (extChartAt I c p) ∈ domain e C P := by
  rw [mem_domain_iff, Homeomorph.symm_apply_apply]
  exact P.cutoff_one_on_core p hp

/-- Within the physical half-plane the unit germ forces membership in the
old compact chart buffer, so the original inverse chart is valid. -/
theorem inverse_mem_buffer {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ upperHalfPlane) : (T).symm y ∈ P.buffer := by
  have hone := (mem_domain_iff e C P).mp hy
  apply P.support_range
  refine ⟨subset_tsupport P.cutoff ?_, uncenter_mem_range e P.modelPoint P.modelPoint_mem_frontier hyU⟩
  rw [mem_support, hone.self_of_nhds]
  exact one_ne_zero

/-- Strictly interior core coordinates map into the original open chartU. -/
theorem inverse_mem_chartU {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) : (T).symm y ∈ chartU I c := by
  refine ⟨P.buffer_subset_target (inverse_mem_buffer e C P hy
    (show y ∈ upperHalfPlane from (show 0 < y 0 from hyU).le)), ?_⟩
  have hi := coordinateFrame_image_model_interior e P.modelPoint
    (coordinate_zero_of_model_boundary e P.modelPoint P.modelPoint_mem_frontier)
  rw [← hi] at hyU
  obtain ⟨z, hz, rfl⟩ := hyU
  simpa only [Homeomorph.symm_apply_apply] using hz

variable (F : C2Immersion (M := M) ((𝓡∂ 2).transContinuousLinearEquiv e))

/-- The localized metric coefficient is the original coefficient on the
entire open unit domain. -/
theorem coefficient_eq {y : CoordinatePlane} (hy : y ∈ domain e C P) (i j : Fin 2) :
    coefficient e C P F i j y =
      fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T).symm y)) := by
  change P.cutoff ((T).symm y) * _ = _
  rw [show P.cutoff ((T).symm y) = 1 from ((mem_domain_iff e C P).mp hy).self_of_nhds,
    one_mul]

/-- Equality holds as an ambient germ, so derivative corrections from the
coefficient cutoff also disappear. -/
theorem coefficient_eventually_eq {y : CoordinatePlane} (hy : y ∈ domain e C P) (i j : Fin 2) :
    coefficient e C P F i j =ᶠ[𝓝 y]
      (fun z ↦ fluxCoeff F (halfSpaceBasis e) c i j ((extChartAt I c).symm ((T).symm z))) := by
  filter_upwards [(isOpen_domain e C P).mem_nhds hy] with z hz
  exact coefficient_eq e C P F hz i j

/-- On the physical interior the within derivative of the localized
coefficient is the original chart derivative in the original basis direction. -/
theorem withinPartial_coefficient {y : CoordinatePlane} (hy : y ∈ domain e C P)
    (hyU : y ∈ openUpperHalfPlane) (i j k : Fin 2) :
    withinPartial (coefficient e C P F j k) i y =
      fderiv ℝ ((fluxCoeff F (halfSpaceBasis e) c j k) ∘ (extChartAt I c).symm)
        ((T).symm y) (halfSpaceBasis e i) := by
  let g := ImmersionPullbackMetric.pullbackContMDiffRiemannianMetric F
  let : RiemannianBundle (fun p : M ↦ TangentSpace I p) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have hzU := inverse_mem_chartU e C P hy hyU
  have hc := ImmersionChartFluxCalculus.contDiffOn_fluxCoeff F (halfSpaceBasis e) c j k
  have hf := (hc.contDiffAt ((isOpen_chartU I c).mem_nhds hzU)).differentiableAt one_ne_zero
  have hT : HasFDerivAt ((T).symm : CoordinatePlane → E)
      (coordinateFrame e).symm.toContinuousLinearMap y := by
    change HasFDerivAt (fun x ↦ (coordinateFrame e).symm
      (x - (-coordinateFrame e P.modelPoint))) _ y
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      (coordinateFrame e).symm.hasFDerivAt.comp y
        ((hasFDerivAt_id y).sub_const (-coordinateFrame e P.modelPoint))
  rw [withinPartial, fderivWithin_of_mem_nhds (upper_mem_nhds hyU),
    (coefficient_eventually_eq e C P F hy j k).fderiv_eq]
  change fderiv ℝ (((fluxCoeff F (halfSpaceBasis e) c j k) ∘ (extChartAt I c).symm) ∘ (T).symm)
    y (coordinateAxis i) = _
  rw [fderiv_comp y hf hT.differentiableAt, hT.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  apply (coordinateFrame e).injective
  change (coordinateFrame e) ((coordinateFrame e).symm (coordinateAxis i)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, coordinateFrame_basis]

end SteklovLean.FullChartCoreDomain

/-- info: 'SteklovLean.FullChartCoreDomain.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.domain

/-- info: 'SteklovLean.FullChartCoreDomain.mem_domain_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.mem_domain_iff

/-- info: 'SteklovLean.FullChartCoreDomain.isOpen_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.isOpen_domain

/-- info: 'SteklovLean.FullChartCoreDomain.reading_mem_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.reading_mem_domain

/-- info: 'SteklovLean.FullChartCoreDomain.inverse_mem_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.inverse_mem_buffer

/-- info: 'SteklovLean.FullChartCoreDomain.inverse_mem_chartU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.inverse_mem_chartU

/-- info: 'SteklovLean.FullChartCoreDomain.coefficient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.coefficient_eq

/-- info: 'SteklovLean.FullChartCoreDomain.coefficient_eventually_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.coefficient_eventually_eq

/-- info: 'SteklovLean.FullChartCoreDomain.withinPartial_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FullChartCoreDomain.withinPartial_coefficient
