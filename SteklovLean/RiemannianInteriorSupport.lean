module

public import SteklovLean.LocalChartSupport
public import SteklovLean.RiemannianBoundaryZeroExtension

@[expose] public section

/-! # Interior support openness for genuine intrinsic harmonic functions

The existing smooth metric flux and scalar chart calculus construct the exact
C2 planar equation on a full open part of the actual chart. Planar UCP then
transfers back through that same local inverse pair.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Bundle Manifold Set Module Filter
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianInteriorSupport
open FullChartAffineWeakJet HalfSpaceBoundaryPrimitive ClosableManifold
open PlanarFluxReflection (Plane)
open PlanarFluxOneSided (positive)
open RiemannianBoundaryZeroExtension (matrix)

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

/-- At every interior point of the actual harmonic scalar support, the support
contains a neighborhood in M. No planar equation or UCP packet is supplied. -/
theorem support_mem_nhds {f : M → ℝ} (hf : ContMDiff 𝓙 𝓘(ℝ, ℝ) ∞ f)
    (hlap : ∀ q, RiemannianSmoothChartFlux.laplacianField 𝓙 f q = 0)
    (c : M) (hc : (𝓙).IsInteriorPoint c) (hcs : c ∈ tsupport f) : tsupport f ∈ 𝓝 c := by
  let F : M → Plane := fun q ↦ (fromPair e).symm (extChartAt 𝓙 c q)
  let G : Plane → M := fun z ↦ (extChartAt 𝓙 c).symm (fromPair e z)
  let U : Set Plane := (fromPair e) ⁻¹' chartU 𝓙 c ∩ {z | 0 < z.1}
  have hU : IsOpen U := ((isOpen_chartU 𝓙 c).preimage (fromPair e).continuous).inter
    (isOpen_lt continuous_const continuous_fst)
  have ht : ∀ z ∈ U, fromPair e z ∈ (extChartAt 𝓙 c).target := fun _ hz ↦ hz.1.1
  have hcpos : 0 < (F c).1 := by
    change extChartAt 𝓙 c c ∈ interior (range 𝓙) at hc
    have hei : interior (e '' range (𝓡∂ 2)) = e '' interior (range (𝓡∂ 2)) :=
      (e.toHomeomorph.image_interior _).symm
    rw [ModelWithCorners.transContinuousLinearEquiv_range, hei] at hc
    obtain ⟨y, hy, hye⟩ := hc
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hy
    change 0 < ((fromPair e).symm (extChartAt 𝓙 c c)).1
    rw [normal_coordinate, ← hye, e.symm_apply_apply]
    exact hy
  have hcU : F c ∈ U := by
    refine ⟨?_, hcpos⟩
    change fromPair e ((fromPair e).symm (extChartAt 𝓙 c c)) ∈ chartU 𝓙 c
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨mem_extChartAt_target c, hc⟩
  have hfchart : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓙 c).symm) (extChartAt 𝓙 c).target := by
    intro y hy
    exact (hf.contMDiffAt.comp_contMDiffWithinAt y
      (contMDiffOn_extChartAt_symm (I := 𝓙) (n := ∞) c y hy)).contDiffWithinAt
  have hw : ContDiffOn ℝ 2 (f ∘ G) U :=
    (hfchart.of_le (by simp)).comp (fromPair e).contDiff.contDiffOn ht
  have hA : ∀ i j, ContDiffOn ℝ 2 (fun z ↦ matrix e c z i j) U := fun i j ↦
    ((RiemannianSmoothFluxRegularity.contDiffOn_fluxCoeff_top 𝓙 b c i j).of_le
      (by simp)).comp (fromPair e).contDiff.contDiffOn ht
  have hpos : ∀ z ∈ U, (matrix e c z).PosDef := by
    intro z hz
    apply RiemannianChartFlux.flux_posDef 𝓙 b c
    simpa only [extChartAt_source] using (extChartAt 𝓙 c).map_target (ht z hz)
  have heq : ∀ z ∈ U, PlanarZeroExtensionEquation.divergence (matrix e c) (f ∘ G) z = 0 := by
    intro z hz
    exact RiemannianBoundaryZeroExtension.divergence_eq_zero e c hf hlap hU hw
      (fun y hy ↦ ht y hy.2) (fun _ _ ↦ rfl) hz hz.2
  have hopen := PlanarInteriorUniqueContinuation.isOpen_inter_tsupport hU hA hpos hw heq
  apply LocalChartSupport.support_mem_nhds (isOpen_extChartAt_source (I := 𝓙) c) hU
    ((fromPair e).symm.continuous.comp_continuousOn (continuousOn_extChartAt c))
    ((continuousOn_extChartAt_symm c).comp (fromPair e).continuous.continuousOn ht)
    (F := F) (G := G) ?_ hopen (mem_extChartAt_source c) hcU hcs
  intro q hq
  change (extChartAt 𝓙 c).symm (fromPair e ((fromPair e).symm (extChartAt 𝓙 c q))) = q
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (extChartAt 𝓙 c).left_inv hq

end SteklovLean.RiemannianInteriorSupport

/-- info: 'SteklovLean.RiemannianInteriorSupport.support_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianInteriorSupport.support_mem_nhds
