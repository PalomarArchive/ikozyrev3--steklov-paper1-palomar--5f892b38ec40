module

public import SteklovLean.RiemannianBoundaryCauchyDifferential
public import SteklovLean.BoundaryCombinationZeroExtension
public import SteklovLean.RiemannianSmoothLaplacian

@[expose] public section

/-! # Zero extension of intrinsic harmonic fields with zero Cauchy data

The original intrinsic equation supplies the variable-coefficient planar
flux equation. Its positive normal coefficient determines the missing second
normal jet. The existing seam theorem then gives an actual C2 zero extension.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianBoundaryZeroExtension

open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive
open PlanarFluxReflection PlanarFluxOneSided
open RiemannianSmoothLaplacian ChartDirectionalDerivative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  [RiemannianBundle (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContinuousRiemannianBundle E
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]
  [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ E
    (fun q : M ↦ TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) q)]

local notation "𝓙" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "b" => halfSpaceBasis e

/-- The genuine intrinsic area-weighted inverse metric in planar coordinates. -/
def matrix (c : M) (z : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ RiemannianChartFlux.fluxCoeff 𝓙 b c i j
    ((extChartAt 𝓙 c).symm (fromPair e z))

theorem contDiffOn_matrix (c : M) {U : Set Plane}
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt 𝓙 c).target)
    (i j : Fin 2) : ContDiffOn ℝ 1 (fun z ↦ matrix e c z i j) (positive ∩ U) :=
  ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top 𝓙 b c i j).of_le
    (by simp)).comp (fromPair e).contDiff.contDiffOn htarget

/-- The agreeing scalar extension has the exact original physical flux,
including at the boundary of the half-domain. -/
theorem flux_eq (c : M) {f : M → ℝ} (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt 𝓙 c).target)
    (heq : EqOn u (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ U))
    (i : Fin 2) :
    EqOn (HalfSpaceDivergenceExpansion.flux (matrix e c) u i)
      (fun z ↦ physicalFlux 𝓙 b c f i ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ U) := by
  intro z hz
  unfold HalfSpaceDivergenceExpansion.flux physicalFlux matrix D
  apply Finset.sum_congr rfl
  intro j _
  rw [HalfSpaceChartJet.derivative_axis e c hU hz (htarget z hz)
    (hf.mdifferentiableAt (by simp))
    ((hu.contDiffAt (hU.mem_nhds hz.2)).differentiableAt (by norm_num)) heq j]

/-- The scalar extension satisfies the variable-coefficient divergence
identity derived from the actual intrinsic Laplacian. -/
theorem divergence_eq_zero (c : M) {f : M → ℝ}
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianSmoothChartFlux.laplacianField 𝓙 f q = 0)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt 𝓙 c).target)
    (heq : EqOn u (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ U))
    {z : Plane} (hz : z ∈ U) (hz0 : 0 < z.1) :
    (∑ i, fderiv ℝ (HalfSpaceDivergenceExpansion.flux (matrix e c) u i) z
      (Basis.finTwoProd ℝ i)) = 0 := by
  have hzP : z ∈ positive ∩ U := ⟨hz0.le, hz⟩
  have hp : (extChartAt 𝓙 c).symm (fromPair e z) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓙 c).map_target (htarget z hzP)
  have hn : positive ∩ U ∈ 𝓝 z := inter_mem
    (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz0)
      (fun y hy ↦ (show 0 ≤ y.1 from hy.le))) (hU.mem_nhds hz)
  have hd (i : Fin 2) : fderiv ℝ (HalfSpaceDivergenceExpansion.flux (matrix e c) u i) z
      (Basis.finTwoProd ℝ i) =
      D 𝓙 b c i (physicalFlux 𝓙 b c f i) ((extChartAt 𝓙 c).symm (fromPair e z)) := by
    apply HalfSpaceChartJet.derivative_axis e c hU hzP (htarget z hzP)
    · exact ((contMDiffOn_physicalFlux 𝓙 b c hf i).contMDiffAt
        ((chartAt (EuclideanHalfSpace 2) c).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    · apply DifferentiableAt.fun_sum
      intro j _
      exact (((contDiffOn_matrix e c htarget i j).contDiffAt hn).differentiableAt
        (by norm_num)).mul
        ((((hu.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _))
    · exact flux_eq e c hf hU hu htarget heq i
  simp_rw [hd]
  have h := (localLaplacian_eq_on_source 𝓙 b c hf hp).trans (hlap _)
  exact (div_eq_zero_iff.mp h).resolve_right
    (RiemannianChartArea.area_pos 𝓙 b c _ hp).ne'

/-- Cauchy vanishing gives zero ordinary value and full first jet on the
planar seam for every agreeing C2 scalar extension. -/
theorem planar_cauchy (c : M) {f : M → ℝ} (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    {U : Set Plane} (hU : IsOpen U) {u : Plane → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (htarget : ∀ z ∈ positive ∩ U, fromPair e z ∈ (extChartAt 𝓙 c).target)
    (heq : EqOn u (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z))) (positive ∩ U))
    (hzero : ∀ q ∈ (𝓙).boundary M, f q = 0 ∧ mvfderiv 𝓙 f q = 0)
    {z : Plane} (hz : z ∈ U) (hz0 : z.1 = 0) : u z = 0 ∧ fderiv ℝ u z = 0 := by
  have hzP : z ∈ positive ∩ U := ⟨by change 0 ≤ z.1; simp [hz0], hz⟩
  have hq := hzero _ (BoundaryCombinationZeroExtension.boundary_point e c hz0 (htarget z hzP))
  refine ⟨(heq hzP).trans hq.1, ?_⟩
  apply ContinuousLinearMap.coe_injective
  apply (Basis.finTwoProd ℝ).ext
  intro i
  change fderiv ℝ u z (Basis.finTwoProd ℝ i) = 0
  rw [HalfSpaceChartJet.derivative_axis e c hU hzP (htarget z hzP)
    (hf.mdifferentiableAt (by simp))
    ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)) heq i, hq.2]
  rfl

/-- Zero Cauchy data for an actual intrinsic harmonic scalar construct a C2
extension by zero across every physical boundary chart. -/
theorem exists_zero_extension {f : M → ℝ}
    (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianSmoothChartFlux.laplacianField 𝓙 f q = 0)
    (hzero : ∀ q ∈ (𝓙).boundary M, f q = 0)
    (hnormal : ∀ q ∈ (𝓙).boundary M,
      mvfderiv 𝓙 f q (RiemannianChartConormal.conormal 𝓙 b q q) = 0)
    (c : M) (hc : c ∈ (𝓙).boundary M) :
    ∃ r > 0, ∃ w : Plane → ℝ,
      ContDiffOn ℝ 2 w (Metric.ball ((fromPair e).symm (extChartAt 𝓙 c c)) r) ∧
      (∀ z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt 𝓙 c c)) r,
        fromPair e z ∈ (extChartAt 𝓙 c).target) ∧
      EqOn w (fun z ↦ f ((extChartAt 𝓙 c).symm (fromPair e z)))
        (positive ∩ Metric.ball ((fromPair e).symm (extChartAt 𝓙 c c)) r) ∧
      (∀ z : Plane, z.1 < 0 → w z = 0) := by
  obtain ⟨r, hr, u, hu, ht, heq⟩ := HalfSpaceScalarExtension.exists_extension e
    (hf.of_le (by simp)) c hc
  have hjet (q : M) (hq : q ∈ (𝓙).boundary M) : f q = 0 ∧ mvfderiv 𝓙 f q = 0 :=
    ⟨hzero q hq, RiemannianBoundaryCauchyDifferential.differential_eq_zero e
      (hf.of_le (by simp)) hzero hnormal q hq⟩
  refine ⟨r, hr, FlatZeroExtension.extend u, ?_, ht, ?_, ?_⟩
  · apply HalfSpaceDivergenceExpansion.contDiffOn_zero_extension Metric.isOpen_ball hu
      (fun z hz hz0 ↦ planar_cauchy e c hf Metric.isOpen_ball hu ht heq hjet hz hz0) (matrix e c)
    · exact contDiffOn_matrix e c ht
    · intro z hz hz0
      have hP : z ∈ positive ∩ Metric.ball ((fromPair e).symm (extChartAt 𝓙 c c)) r :=
        ⟨by change 0 ≤ z.1; simp [hz0], hz⟩
      have hp : (extChartAt 𝓙 c).symm (fromPair e z) ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
        simpa only [extChartAt_source] using (extChartAt 𝓙 c).map_target (ht z hP)
      exact (show 0 < matrix e c z 0 0 from
        (RiemannianChartFlux.flux_posDef 𝓙 b c _ hp).diag_pos).ne'
    · exact fun z hz hz0 ↦ divergence_eq_zero e c hf hlap Metric.isOpen_ball hu ht heq hz hz0
  · intro z hz
    simpa only [FlatZeroExtension.extend, ite_eq_left (show 0 ≤ z.1 from hz.1)] using heq hz
  · intro z hz
    simp [FlatZeroExtension.extend, not_le.mpr hz]

end SteklovLean.RiemannianBoundaryZeroExtension

/-- info: 'SteklovLean.RiemannianBoundaryZeroExtension.divergence_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryZeroExtension.divergence_eq_zero

/-- info: 'SteklovLean.RiemannianBoundaryZeroExtension.exists_zero_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianBoundaryZeroExtension.exists_zero_extension
