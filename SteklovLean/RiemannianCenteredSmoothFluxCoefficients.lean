module

public import SteklovLean.BoundaryEnergyLocalization
public import SteklovLean.RiemannianSmoothFluxRegularity

@[expose] public section

/-!
# Smooth intrinsic flux coefficients in a centered boundary chart

A compactly supported model-space cutoff is pulled through the affine
centering used by the half-space argument and multiplied by the genuine
Riemannian flux matrix.  Only one-sided smoothness on the closed half-plane is
claimed: no extension of the metric across the manifold boundary is used.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianCenteredSmoothFluxCoefficients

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

/-- The genuine area-weighted inverse metric, localized by a model-space
cutoff and expressed in the centered half-space coordinates. -/
def coefficient (ψ : E → ℝ) (i j : Fin 2) (x : CoordinatePlane) : ℝ :=
  ψ ((T).symm x) *
    fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm x))

private theorem smooth_uncenter
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) (z : E) :
    ContDiff ℝ ∞
      (affine (coordinateFrame e) (-coordinateFrame e z)).symm := by
  change ContDiff ℝ ∞ (fun y ↦ (coordinateFrame e).symm
    (y - (-coordinateFrame e z)))
  exact (coordinateFrame e).symm.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The localized coefficient is smooth to every order from within the
physical closed half-plane.  The cutoff need only remain in the chart target
where that half-plane actually meets its support. -/
theorem contDiffOn_coefficient {ψ : E → ℝ}
    (hz : z ∈ frontier (range I))
    (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ∩ range I ⊆ (extChartAt I c).target)
    (i j : Fin 2) :
    ContDiffOn ℝ ∞ (coefficient e c z ψ i j) upperHalfPlane := by
  have hT := smooth_uncenter e z
  intro x hx
  have hr := FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx
  by_cases hS : (T).symm x ∈ tsupport ψ
  · have htarget := hψs ⟨hS, hr⟩
    have hp : (extChartAt I c).symm ((T).symm x) ∈
        (chartAt (EuclideanHalfSpace 2) c).source := by
      simpa only [extChartAt_source] using (extChartAt I c).map_target htarget
    have hi :=
      (RiemannianSmoothFluxRegularity.contMDiffAt_fluxCoeff_top
        I b c _ hp i j).comp_contMDiffWithinAt ((T).symm x)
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

/-- Compact support is inherited from the cutoff after affine recentering. -/
theorem hasCompactSupport_coefficient {ψ : E → ℝ}
    (hψc : HasCompactSupport ψ) (i j : Fin 2) :
    HasCompactSupport (coefficient e c z ψ i j) :=
  (hψc.comp_homeomorph (T).symm).mul_right

/-- On the plateau of the cutoff, the localized coefficient is literally the
physical chart flux coefficient. -/
theorem coefficient_eq_physical {ψ : E → ℝ} {x : CoordinatePlane}
    (hψx : ψ ((T).symm x) = 1) (i j : Fin 2) :
    coefficient e c z ψ i j x =
      fluxCoeff I b c i j ((extChartAt I c).symm ((T).symm x)) := by
  simp only [coefficient, hψx, one_mul]

end SteklovLean.RiemannianCenteredSmoothFluxCoefficients

/-- info: 'SteklovLean.RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient

/-- info: 'SteklovLean.RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianCenteredSmoothFluxCoefficients.coefficient_eq_physical
