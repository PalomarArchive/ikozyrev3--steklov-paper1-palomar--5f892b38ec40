module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourSource
public import SteklovLean.HalfSpaceEnergyCutoff

@[expose] public section

/-!
# One common localized source package at boundary depth four

The sixteen retained depth-four equations share one open core and one open
seam carrier.  This module chooses a single plateau cutoff inside that
carrier and packages the seam-crossing first approximations of all sixteen
complete equation sources.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E)
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ M]
  (c : M) (z : E)

local notation "I" => ModelWithCorners.transContinuousLinearEquiv (𝓡∂ 2) e
local notation "T" => affine (coordinateFrame e) (-coordinateFrame e z)

/-- The depth-four seam carrier admits one energy cutoff whose support and
plateau lie in the common domains of all sixteen retained equations. -/
theorem RootData.DepthFourPackage.exists_commonBoundaryEnergyCutoff
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    ∃ (η : CoordinatePlane → ℝ) (U : Set CoordinatePlane) (C : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ F.carrier ∧
      tsupport η ∩ openUpperHalfPlane ⊆ F.core ∧
      IsOpen U ∧ T z ∈ U ∧ U ⊆ F.carrier ∧
      U ∩ openUpperHalfPlane ⊆ F.core ∧
      (∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1) ∧
      0 < C ∧ ∀ x,
        (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp F.carrier_open
    (T z) F.center_mem_carrier
  let K := Metric.closedBall (T z) (ε / 4)
  let V := Metric.ball (T z) (ε / 2)
  have hK : IsCompact K := isCompact_closedBall (x := T z) (r := ε / 4)
  have hV : IsOpen V := Metric.isOpen_ball
  have hKV : K ⊆ V :=
    Metric.closedBall_subset_ball (by linarith : ε / 4 < ε / 2)
  obtain ⟨η, C, hη, hηc, hηV, hηone, hηrange, hC, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hV hKV
  let U := Metric.ball (T z) (ε / 4)
  have hVcarrier : V ⊆ F.carrier := by
    intro x hx
    apply hball
    exact Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hx
  have hUcarrier : U ⊆ F.carrier := by
    intro x hx
    exact hVcarrier
      (Metric.ball_subset_ball (by linarith : ε / 4 ≤ ε / 2) hx)
  refine ⟨η, U, C, hη, hηc, hηV.trans hVcarrier, ?_,
    Metric.isOpen_ball, ?_, hUcarrier, ?_, ?_, hηrange, hC, hηderiv⟩
  · exact fun x hx ↦ F.carrier_upper ⟨hVcarrier (hηV hx.1), hx.2⟩
  · rw [Metric.mem_ball]
    simpa only [dist_self] using (show 0 < ε / 4 by positivity)
  · exact fun x hx ↦ F.carrier_upper ⟨hUcarrier hx.1, hx.2⟩
  · intro x hx
    exact hηone x (Metric.ball_subset_closedBall hx)

/-- A single cutoff and the first-order smooth approximations of all sixteen
literal depth-four sources. -/
structure RootData.DepthFourSourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) where
  η : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  C : ℝ
  η_smooth : ContDiff ℝ ∞ η
  η_compact : HasCompactSupport η
  support_carrier : tsupport η ⊆ F.carrier
  support_core : tsupport η ∩ openUpperHalfPlane ⊆ F.core
  U_open : IsOpen U
  center_mem : T z ∈ U
  U_carrier : U ⊆ F.carrier
  U_core : U ∩ openUpperHalfPlane ⊆ F.core
  η_one : ∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  η_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1
  C_pos : 0 < C
  derivative_bound : ∀ x,
    (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ C
  sourceApprox : ∀ parent k next last,
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * D.depthFourSource e c z parent k next last x)
      (fun q x ↦
        η x * F.physicalSourceExpressionDerivative e c z parent k next last q x +
        D.depthFourSource e c z parent k next last x *
          fderiv ℝ η x (coordinateAxis q))

theorem RootData.DepthFourPackage.exists_sourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    Nonempty (RootData.DepthFourSourcePackage e c z F) := by
  obtain ⟨η, U, C, hη, hηc, hsupportCarrier, hsupportCore, hU,
    hcenter, hUcarrier, hUcore, hηone, hηrange, hC, hderiv⟩ :=
    F.exists_commonBoundaryEnergyCutoff e c z
  exact ⟨
    { η := η
      U := U
      C := C
      η_smooth := hη
      η_compact := hηc
      support_carrier := hsupportCarrier
      support_core := hsupportCore
      U_open := hU
      center_mem := hcenter
      U_carrier := hUcarrier
      U_core := hUcore
      η_one := hηone
      η_range := hηrange
      C_pos := hC
      derivative_bound := hderiv
      sourceApprox := fun parent k next last ↦
        F.boundaryLocalizedDepthFourSourceApprox e c z parent k next last
          η hη hηc hsupportCore }⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_sourcePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_sourcePackage

end AxiomCheck
