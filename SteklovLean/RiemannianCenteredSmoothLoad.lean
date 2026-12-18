module

public import SteklovLean.BoundaryEnergyLocalization
public import SteklovLean.RiemannianSmoothFluxRegularity

@[expose] public section

/-!
# Actual smooth source in a centered boundary chart

The coordinate load is the chart area density times the physical smooth
load and a cutoff. Smoothness is asserted only on the closed half-plane.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module Function
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCenteredSmoothLoad

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open RiemannianChartFlux

set_option autoImplicit false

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
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun p : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) p)]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The literal area-weighted physical load, localized in the chart. -/
def load (ψ : E → ℝ) (ρ : M → ℝ) (x : CoordinatePlane) : ℝ :=
  ψ ((T).symm x) *
    (RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
      ρ ((extChartAt I c).symm ((T).symm x)))

private theorem smooth_uncenter
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E) :
    ContDiff ℝ ∞
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm := by
  change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm
    (y - (-coordinateFrame e z)))
  exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- Smoothness up to the physical boundary, derived from the smooth metric
and physical source. No ambient extension of either is required. -/
theorem contDiffOn_load (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    {ψ : E → ℝ}
    (hz : z ∈ frontier (range I))
    (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    :
    ContDiffOn ℝ ∞ (load e c z ψ ρ) upperHalfPlane := by
  have hT := smooth_uncenter e z
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx
  by_cases hS : (T).symm x ∈ tsupport ψ
  · have htarget := hψs ⟨hS, hr⟩
    have hp : (extChartAt I c).symm ((T).symm x) ∈
        (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target htarget
    have hi :=
      ((RiemannianSmoothFluxRegularity.contMDiffAt_area_top
        I b c _ hp).mul hρ.contMDiffAt).comp_contMDiffWithinAt ((T).symm x)
          (contMDiffWithinAt_extChartAt_symm_range (n := ∞) c htarget)
    have hc := hi.contDiffWithinAt.comp x hT.contDiffAt.contDiffWithinAt
      (fun y hy ↦ FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hy)
    exact ((hψ.comp hT).contDiffAt.contDiffWithinAt).mul hc
  · have he := (notMem_tsupport_iff_eventuallyEq.mp hS).comp_tendsto
      hT.continuous.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change ψ ((T).symm y) = 0 at hy
    change ψ ((T).symm y) * _ = 0
    rw [hy, zero_mul]

theorem hasCompactSupport_load {ψ : E → ℝ}
    (hψc : HasCompactSupport ψ) (ρ : M → ℝ) :
    HasCompactSupport (load e c z ψ ρ) :=
  (hψc.comp_homeomorph (T).symm).mul_right

/-- On a cutoff plateau the constructed load is exactly the physical density. -/
theorem load_eq_physical {ψ : E → ℝ} (ρ : M → ℝ) {x : CoordinatePlane}
    (hψx : ψ ((T).symm x) = 1) :
    load e c z ψ ρ x =
      RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
        ρ ((extChartAt I c).symm ((T).symm x)) := by
  simp only [load, hψx, one_mul]

/-- The same identity for a physical source specified on a compact carrier.
The support condition is automatic for `K = univ` on a compact manifold. -/
theorem density_eq_load {ψ : E → ℝ} (ρ : M → ℝ) {K : Set M}
    (hρK : support ρ ⊆ K) {x : CoordinatePlane}
    (hψx : ψ ((T).symm x) = 1) :
    RiemannianChartArea.area I b c ((extChartAt I c).symm ((T).symm x)) *
      (K.indicator ρ) ((extChartAt I c).symm ((T).symm x)) = load e c z ψ ρ x := by
  rw [load_eq_physical e c z ρ hψx]
  congr 1
  by_cases hp : (extChartAt I c).symm ((T).symm x) ∈ K
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp]
    symm
    exact notMem_support.mp (fun h ↦ hp (hρK h))

end SteklovLean.RiemannianCenteredSmoothLoad

/-- info: 'SteklovLean.RiemannianCenteredSmoothLoad.contDiffOn_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredSmoothLoad.contDiffOn_load

/-- info: 'SteklovLean.RiemannianCenteredSmoothLoad.density_eq_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredSmoothLoad.density_eq_load
