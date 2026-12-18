module

public import SteklovLean.HalfSpaceDifferenceNeighborhood
public import SteklovLean.HalfSpaceEnergyLift

@[expose] public section

noncomputable section
open Set Function Manifold Filter
open scoped ContDiff Topology Manifold
namespace SteklovLean.BoundaryDifferenceModelNeighborhood
open HalfSpaceW22Extension HalfSpaceW22SeamClosure HalfSpaceDirichletDifference
open HalfSpaceTangentialTranslation
open FullChartAffineWeakJet AffineHaarWeakTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  (c : M) (z : E)
local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- Geometry chooses a compact actual model-chart buffer and a smooth cutoff
which is locally one on shifted cutoff supports and ALL small-step test supports. -/
theorem exists_buffer (hz : z ∈ frontier (range I))
    {η : CoordinatePlane → ℝ} (hc : HasCompactSupport η)
    {U : Set CoordinatePlane} (hU : IsOpen U) (hs : tsupport η ∩ upperHalfPlane ⊆ U)
    (hchart : ∀ y ∈ range I, T y ∈ U → y ∈ (extChartAt I c).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (K : Set E) (ψ : E → ℝ),
      IsCompact K ∧ K ⊆ (extChartAt I c).target ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ∩ range I ⊆ K ∧
      (∀ x ∈ tsupport η ∩ upperHalfPlane, ∀ s : ℝ, ‖boundaryPoint s‖ < δ →
        let y := (T).symm (tangentShift s x)
        y ∈ K ∧ (ψ =ᶠ[𝓝 y] fun _ ↦ 1) ∧ ψ y = 1 ∧ fderiv ℝ ψ y = 0) ∧
      ∀ (f : CoordinatePlane → ℝ) (a : ℝ), ‖boundaryPoint (-a)‖ < δ →
        ∀ x ∈ tsupport (difference (fun y ↦ (η y)^2 * difference f a y) (-a)) ∩ upperHalfPlane,
          (T).symm x ∈ K ∧ (ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1) ∧
            ψ ((T).symm x) = 1 ∧ fderiv ℝ ψ ((T).symm x) = 0 := by
  obtain ⟨δ, hδ, B, C, χ, hB, hC, hBC, hCU, hχ, hχc, hχC, hχB, hshift, htest⟩ :=
    HalfSpaceDifferenceNeighborhood.cutoff hc hU hs
  let K := (T).symm '' (C ∩ upperHalfPlane)
  let ψ : E → ℝ := χ ∘ T
  have hK : IsCompact K := (hC.inter_right HalfSpaceWithinGreen.isClosed_upper).image (T).symm.continuous
  have hKT : K ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    apply hchart _ (FullChartBoundaryPullbackApprox.uncenter_mem_range e z hz hx.2)
    simpa only [Homeomorph.apply_symm_apply] using hCU hx.1
  have hT : ContDiff ℝ ∞ T := (coordinateFrame e).contDiff.add contDiff_const
  have hread (x : CoordinatePlane) (hxB : x ∈ B) (hx : x ∈ upperHalfPlane) :
      (T).symm x ∈ K ∧ (ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1) ∧
        ψ ((T).symm x) = 1 ∧ fderiv ℝ ψ ((T).symm x) = 0 := by
    have he : ψ =ᶠ[𝓝 ((T).symm x)] fun _ ↦ 1 := by
      have ht : Tendsto T (𝓝 ((T).symm x)) (𝓝 x) := by
        simpa only [ContinuousAt, Homeomorph.apply_symm_apply] using
          ((T).continuous.continuousAt (x := (T).symm x))
      have hh := (hχB x hxB).1.comp_tendsto ht
      simpa only [Homeomorph.apply_symm_apply, Function.comp_def, ψ] using hh
    exact ⟨⟨x, ⟨hBC hxB, hx⟩, rfl⟩, he, he.self_of_nhds, by rw [he.fderiv_eq]; simp⟩
  refine ⟨δ, hδ, K, ψ, hK, hKT, hχ.comp hT, hχc.comp_homeomorph T, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨T y, ⟨hχC (tsupport_comp_subset_preimage χ (T).continuous hy.1),
      HalfSpaceEnergyLift.center_mem_upper e z hz hy.2⟩, (T).symm_apply_apply y⟩
  · intro x hx s hsmall
    exact hread _ (hshift x hx s hsmall) (by
      simpa [tangentShift, upperHalfPlane, boundaryPoint] using hx.2)
  · intro f a ha x hx
    exact hread x (htest f a ha hx) hx.2

end SteklovLean.BoundaryDifferenceModelNeighborhood

/-- info: 'SteklovLean.BoundaryDifferenceModelNeighborhood.exists_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.BoundaryDifferenceModelNeighborhood.exists_buffer
