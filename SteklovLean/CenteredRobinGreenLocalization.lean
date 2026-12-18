module

public import SteklovLean.OriginalCenteredFluxRegularity
public import SteklovLean.FullChartRobinBoundaryLocalization
public import SteklovLean.CenteredRobinWeakEquation

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold MeasureTheory Set Filter Function
open scoped ContDiff Manifold Topology ENNReal BigOperators
namespace SteklovLean.CenteredRobinGreenLocalization
open BoundaryInteriorAtlas ImmersionCoordinates ImmersionFluxDerivatives
open FullChartAffineWeakJet AffineHaarWeakTransport FullChartBoundaryParameter
open FullChartBoundaryLength FullChartGlobalBoundaryMeasure
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceWithinGreen
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" z => affine (coordinateFrame e) (-coordinateFrame e z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] in
/-- The same compact cutoff used for the Green fields makes the actual
metric coefficients C1 within the entire half-plane. Outside the valid chart
the cutoff vanishes on a neighborhood, so no metric extension is assumed. -/
theorem coefficient_regular (F : C2Immersion (M := M) I) (c : M) (z : E) {W : Set CoordinatePlane} (hW : IsOpen W)
    (hWT : ∀ x ∈ W ∩ upperHalfPlane, (T z).symm x ∈ (extChartAt I c).target)
    (χ : CoordinatePlane → ℝ) (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ W)
    (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun x ↦ χ x * fluxCoeff F b c i j ((extChartAt I c).symm ((T z).symm x)))
      upperHalfPlane := by
  intro x hx
  by_cases hxχ : x ∈ tsupport χ
  · have hreg := (OriginalCenteredFluxRegularity.regular e F c z i j).mono hWT
    have hat := (hreg x ⟨hs hxχ, hx⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (hW.mem_nhds (hs hxχ))) self_mem_nhdsWithin)
    exact ((hχ.of_le (by norm_num)).contDiffAt.contDiffWithinAt).mul hat
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
    change χ y = 0 at hy
    rw [hy, zero_mul]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology M] in
/-- A compact half-plane cutoff supported in a genuine chart gives the
literal density-weighted physical L2 reading on the whole boundary line. -/
theorem load_memLp (F : C2Immersion (M := M) I) (c : M) (z : E)
    (C : CountableChartCover (M := M) I) (hb : IsCompact ((I).boundary M))
    (hz : z ∈ frontier (range I)) {W : Set CoordinatePlane}
    (hWT : ∀ x ∈ W ∩ upperHalfPlane, (T z).symm x ∈ (extChartAt I c).target)
    (χ : CoordinatePlane → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ W) {r : M → ℝ} (hr : MemLp r 2 (boundaryMeasure e C F hb)) :
    MemLp (fun t ↦ density e z c F t * (χ (boundaryPoint t) * r (physicalPoint e z c t)))
      2 volume := by
  let K := (T z).symm '' (tsupport χ ∩ upperHalfPlane)
  have hK : IsCompact K := (hc.inter_right isClosed_upper).image (T z).symm.continuous
  have hKT : K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact hWT x ⟨hs hx.1, hx.2⟩
  let ψ := fun y ↦ χ ((T z) y)
  have hψ : Continuous ψ := hχ.comp (T z).continuous
  have hψs : tsupport ψ ∩ range I ⊆ K := by
    intro y hy
    exact ⟨(T z) y, ⟨tsupport_comp_subset_preimage χ (T z).continuous hy.1,
      HalfSpaceEnergyLift.center_mem_upper e z hz hy.2⟩, (T z).symm_apply_apply y⟩
  have h := (FullChartRobinBoundaryLocalization.cutoff_memLp e C F hb c z hz
    hK hKT ψ hψ hψs hr).2
  simpa only [ψ, linePoint_eq_inverse_affine, Homeomorph.apply_symm_apply] using h

end SteklovLean.CenteredRobinGreenLocalization

/-- info: 'SteklovLean.CenteredRobinGreenLocalization.coefficient_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CenteredRobinGreenLocalization.coefficient_regular

/-- info: 'SteklovLean.CenteredRobinGreenLocalization.load_memLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.CenteredRobinGreenLocalization.load_memLp
