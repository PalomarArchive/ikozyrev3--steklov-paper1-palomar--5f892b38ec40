module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFourSymmetry

@[expose] public section

/-!
# Transfer of local boundary `H³` data at depth four

This module packages the repeated local conclusion of the boundary energy
argument and proves that it is invariant under almost-everywhere equality of
state Hessians on the common core.  Historical permutations can therefore be
handled by one theorem rather than by one proof for every four-letter word.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpacePairNormalGainTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open VariableEllipticWeakJetState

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

/-- Complete local third-order boundary data for one physical weak `H²`
state, including the nested `L²` domains used by the two normal closures. -/
def RootData.DepthFourLocalH3
    (core : Set CoordinatePlane)
    (child : GlobalWeakH2State volume coordinateAxis)
    (center : CoordinatePlane) : Prop :=
  ∃ r : ℝ, 0 < r ∧
    closedBall center r ∩ openUpperHalfPlane ⊆ core ∧
    ∃ H : Fin 2 → CoordinatePlane → ℝ,
      (∀ i : Fin 2,
        MemLp (H i) 2 ((volume.restrict upperHalfPlane).restrict
          (closedBall center r)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 i) (H i) (coordinateAxis 1)
          (closedBall center r ∩ openUpperHalfPlane)) ∧
      WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
        (child.hessian 1 1) (H 0) (coordinateAxis 0)
        (closedBall center r ∩ openUpperHalfPlane) ∧
      ∃ N : CoordinatePlane → ℝ,
        MemLp N 2 (volume.restrict
          (closedBall center (r / 2) ∩ upperHalfPlane)) ∧
        WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
          (child.hessian 1 0) N (coordinateAxis 0)
          (ball center (r / 2) ∩ openUpperHalfPlane) ∧
        ∃ Q : CoordinatePlane → ℝ,
          MemLp Q 2 (volume.restrict
            (closedBall center (r / 4) ∩ upperHalfPlane)) ∧
          WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
            (child.hessian 0 0) Q (coordinateAxis 0)
            (ball center (r / 4) ∩ openUpperHalfPlane)

/-- Complete local `H³` data transfers across AE equality of all Hessian
components on the common core. -/
theorem RootData.DepthFourLocalH3.congr_hessian
    {core : Set CoordinatePlane}
    {source child : GlobalWeakH2State volume coordinateAxis}
    {center : CoordinatePlane}
    (hsource : RootData.DepthFourLocalH3 core source center)
    (heq : ∀ j i : Fin 2, ∀ᵐ x ∂volume, x ∈ core →
      source.hessian j i x = child.hessian j i x) :
    RootData.DepthFourLocalH3 core child center := by
  obtain ⟨r, hr, hcore, H, hH, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩ := hsource
  have heqMain (j i : Fin 2) : ∀ᵐ x ∂volume,
      x ∈ closedBall center r ∩ openUpperHalfPlane →
        source.hessian j i x = child.hessian j i x := by
    filter_upwards [heq j i] with x hx hxU
    exact hx (hcore hxU)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 i) (H i) (coordinateAxis 1)
      (closedBall center r ∩ openUpperHalfPlane) :=
    (hH i).2.congr_ae_on (heqMain 1 i) (.of_forall fun _ _ ↦ rfl)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 1) (H 0) (coordinateAxis 0)
      (closedBall center r ∩ openUpperHalfPlane) :=
    hmixed.congr_ae_on (heqMain 1 1) (.of_forall fun _ _ ↦ rfl)
  have heqHalf : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 2) ∩ openUpperHalfPlane →
        source.hessian 1 0 x = child.hessian 1 0 x := by
    filter_upwards [heq 1 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 1 0) N (coordinateAxis 0)
      (ball center (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.congr_ae_on heqHalf (.of_forall fun _ _ ↦ rfl)
  have heqQuarter : ∀ᵐ x ∂volume,
      x ∈ ball center (r / 4) ∩ openUpperHalfPlane →
        source.hessian 0 0 x = child.hessian 0 0 x := by
    filter_upwards [heq 0 0] with x hx hxU
    apply hx
    apply hcore
    exact ⟨ball_subset_closedBall
      (ball_subset_ball (by linarith [hr]) hxU.1), hxU.2⟩
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      (child.hessian 0 0) Q (coordinateAxis 0)
      (ball center (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.congr_ae_on heqQuarter (.of_forall fun _ _ ↦ rfl)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨(hH i).1, htan i⟩,
    hmixed', N, hNL, hnormal', Q, hQL, hQnormal'⟩

/-- The direct energy gain for `[1,1,1,1]`, shrunk into the common
depth-four core, is an instance of the reusable local-data predicate. -/
theorem RootData.DepthFourPackage.tangential_localH3
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    RootData.DepthFourLocalH3 F.core
      (transportedState (F.state e c z 1 1 1 1)) (T z) := by
  obtain ⟨r₀, hr₀, H, hH, hmixed, N, hNL, hnormal,
    Q, hQL, hQnormal⟩ := F.exists_tangentialLocalH3 e c z
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp F.carrier_open
    (T z) F.center_mem_carrier
  let r := min r₀ (ε / 2)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcore : closedBall (T z) r ∩ openUpperHalfPlane ⊆ F.core := by
    intro x hx
    apply F.carrier_upper
    exact ⟨hball (mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt hrε)), hx.2⟩
  have hHL (i : Fin 2) : MemLp (H i) 2
      ((volume.restrict upperHalfPlane).restrict (closedBall (T z) r)) :=
    (hH i).1.mono_measure
      (Measure.restrict_mono (closedBall_subset_closedBall hrr₀) le_rfl)
  have htan (i : Fin 2) : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((transportedState (F.state e c z 1 1 1 1)).hessian 1 i)
      (H i) (coordinateAxis 1)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    (hH i).2.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hmixed' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((transportedState (F.state e c z 1 1 1 1)).hessian 1 1)
      (H 0) (coordinateAxis 0)
      (closedBall (T z) r ∩ openUpperHalfPlane) :=
    hmixed.restrict (fun _ hx ↦
      ⟨closedBall_subset_closedBall hrr₀ hx.1, hx.2⟩)
  have hhalf : closedBall (T z) (r / 2) ∩ upperHalfPlane ⊆
      closedBall (T z) (r₀ / 2) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hNL' : MemLp N 2 (volume.restrict
      (closedBall (T z) (r / 2) ∩ upperHalfPlane)) :=
    hNL.mono_measure (Measure.restrict_mono hhalf le_rfl)
  have hnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((transportedState (F.state e c z 1 1 1 1)).hessian 1 0) N
      (coordinateAxis 0)
      (ball (T z) (r / 2) ∩ openUpperHalfPlane) :=
    hnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  have hquarter : closedBall (T z) (r / 4) ∩ upperHalfPlane ⊆
      closedBall (T z) (r₀ / 4) ∩ upperHalfPlane := by
    intro x hx
    exact ⟨closedBall_subset_closedBall (by gcongr) hx.1, hx.2⟩
  have hQL' : MemLp Q 2 (volume.restrict
      (closedBall (T z) (r / 4) ∩ upperHalfPlane)) :=
    hQL.mono_measure (Measure.restrict_mono hquarter le_rfl)
  have hQnormal' : WeakDeriv.HasWeakLineDerivAtOnLocallyL2 volume
      ((transportedState (F.state e c z 1 1 1 1)).hessian 0 0) Q
      (coordinateAxis 0)
      (ball (T z) (r / 4) ∩ openUpperHalfPlane) :=
    hQnormal.restrict (fun _ hx ↦
      ⟨ball_subset_ball (by gcongr) hx.1, hx.2⟩)
  exact ⟨r, hr, hcore, H, fun i ↦ ⟨hHL i, htan i⟩,
    hmixed', N, hNL', hnormal', Q, hQL', hQnormal'⟩

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourLocalH3.congr_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourLocalH3.congr_hessian

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.tangential_localH3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.tangential_localH3

end AxiomCheck
