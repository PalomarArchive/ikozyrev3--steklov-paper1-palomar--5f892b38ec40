module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryChildH3
public import SteklovLean.RiemannianBoundaryJetRetainedEquation
public import SteklovLean.HalfSpaceUpperGreenGlobalWeakState
public import SteklovLean.HalfSpaceUpperGreenRetainedEquation

@[expose] public section

/-!
# Reflected successor states from the tangential child's local H³ jet

The local child jet is localized across the seam, reflected, and transported
back to pair coordinates.  This produces the actual global weak `H²` states
needed at the next absolute derivative level while retaining a common
physical plateau and a boundary carrier.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport HalfSpaceUpperGreenRetainedEquation
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceSymmetricWeakFiniteJet
open RiemannianBoundaryJetRetainedEquation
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

/-- Arrow-coordinate state of the reflected tangential child. -/
abbrev RootData.tangentialChild
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :=
  transportedState (RootData.reflectedChildState e c z data 1)

/-- One complete reflected successor package constructed from the local H³
jet of the tangential child. -/
structure RootData.TangentialGrandchildPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) where
  radius : ℝ
  radius_pos : 0 < radius
  H : Fin 2 → CoordinatePlane → ℝ
  N : CoordinatePlane → ℝ
  Q : CoordinatePlane → ℝ
  localJet :
    let K := closedBall (T z) (radius / 4) ∩ upperHalfPlane
    LocalUpperWeakFiniteJet 3
      (ball (T z) (radius / 4) ∩ openUpperHalfPlane)
      (boundaryJet data.tangentialChild.value data.tangentialChild.gradient
        data.tangentialChild.hessian (fun i ↦ K.indicator (H i))
        (K.indicator N) (K.indicator Q))
  symmetricJet : SymmetricUpperWeakFiniteJet 3
    (ball (T z) (radius / 4) ∩ openUpperHalfPlane)
  cutoff : CoordinatePlane → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_compact : HasCompactSupport cutoff
  core : Set CoordinatePlane
  core_open : IsOpen core
  core_upper : core ⊆ openUpperHalfPlane
  core_parent : core ⊆ data.core
  carrier : Set CoordinatePlane
  carrier_open : IsOpen carrier
  center_mem_carrier : T z ∈ carrier
  carrier_upper : carrier ∩ openUpperHalfPlane ⊆ core
  cutoff_support : tsupport cutoff ∩ openUpperHalfPlane ⊆
    ball (T z) (radius / 4) ∩ openUpperHalfPlane
  cutoff_one : ∀ x ∈ core, cutoff =ᶠ[nhds x] fun _ ↦ (1 : ℝ)

/-- The reflected pair-coordinate successor selected by direction `k`. -/
def RootData.TangentialGrandchildPackage.state
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k : Fin 2) :
    GlobalWeakH2State volume (Basis.finTwoProd ℝ) :=
  pairState (ofLocalUpperWeakFiniteJet P.localJet P.cutoff P.cutoff_smooth
    P.cutoff_compact P.cutoff_support [k] (by norm_num))

/-- The local child H³ theorem canonically produces a reflected successor
package with a seam neighborhood and strict-upper equation core. -/
theorem RootData.exists_tangentialGrandchildPackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f) (g := g) (h := h)) :
    Nonempty data.TangentialGrandchildPackage := by
  obtain ⟨r, hr, H, hH, hmixed, N, hNL, hnormal, Q, hQL, hQnormal⟩ :=
    RootData.exists_reflectedTangentialChildLocalH3 e c z data
  let K := closedBall (T z) (r / 4) ∩ upperHalfPlane
  let V := ball (T z) (r / 4) ∩ openUpperHalfPlane
  let jetData : LocalUpperWeakFiniteJet 3 V
      (boundaryJet data.tangentialChild.value data.tangentialChild.gradient
        data.tangentialChild.hessian (fun i ↦ K.indicator (H i))
        (K.indicator N) (K.indicator Q)) :=
    HalfSpaceBoundaryH3FiniteJet.of_fourBoundaryDerivatives
      (RootData.reflectedChildInteriorApprox e c z data 1) (T z)
      r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hmixed hNL hnormal hQL hQnormal
  let symmetric : SymmetricUpperWeakFiniteJet 3 V :=
    HalfSpaceBoundaryH3FiniteJet.symmetricOf_fourBoundaryDerivatives
      (RootData.reflectedChildInteriorApprox e c z data 1) (T z)
      r hr H N Q (fun i ↦ (hH i).1) (fun i ↦ (hH i).2)
      hNL hnormal hQL hQnormal
  obtain ⟨χ, U, carrier, hχ, hχc, hχV, hU, hUupper, hUcarrier,
      hcarrier, hcenter, _hcarrierCarrier, hcarrierUpper, hχone⟩ :=
    exists_boundaryReflectionCutoffIn (T z) hr data.coreCarrier_open
      data.center_mem_coreCarrier
  exact ⟨
    { radius := r
      radius_pos := hr
      H := H
      N := N
      Q := Q
      localJet := jetData
      symmetricJet := symmetric
      cutoff := χ
      cutoff_smooth := hχ
      cutoff_compact := hχc
      core := U
      core_open := hU
      core_upper := hUupper
      core_parent := fun x hx ↦
        data.coreCarrier_upper ⟨hUcarrier hx, hUupper hx⟩
      carrier := carrier
      carrier_open := hcarrier
      center_mem_carrier := hcenter
      carrier_upper := hcarrierUpper
      cutoff_support := hχV
      cutoff_one := hχone }⟩

/-- On the strict-upper plateau, the reflected successor value is the
corresponding first derivative of the tangential child. -/
theorem RootData.TangentialGrandchildPackage.state_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.core) :
    (P.state e c z k).value (pairToArrow.symm x) =
      data.tangentialChild.gradient k x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau P.localJet P.cutoff
    P.cutoff_smooth P.cutoff_compact P.cutoff_support [k] (by norm_num)
      (HalfSpaceWithinApprox.open_upper_subset (P.core_upper hx))
      (P.cutoff_one x hx)
  simpa [RootData.TangentialGrandchildPackage.state, pairState, boundaryJet]
    using H.1

/-- The successor gradient reads the tangential child's Hessian row on the
same plateau. -/
theorem RootData.TangentialGrandchildPackage.state_gradient
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k j : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.core) :
    (P.state e c z k).gradient j (pairToArrow.symm x) =
      data.tangentialChild.hessian k j x := by
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau P.localJet P.cutoff
    P.cutoff_smooth P.cutoff_compact P.cutoff_support [k] (by norm_num)
      (HalfSpaceWithinApprox.open_upper_subset (P.core_upper hx))
      (P.cutoff_one x hx)
  simpa [RootData.TangentialGrandchildPackage.state, pairState, boundaryJet]
    using H.2.1 j

/-- The successor Hessian reads the zero-extended fourth-order child slot on
the same plateau. -/
theorem RootData.TangentialGrandchildPackage.state_hessian
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k j i : Fin 2)
    {x : CoordinatePlane} (hx : x ∈ P.core) :
    let K := closedBall (T z) (P.radius / 4) ∩ upperHalfPlane
    (P.state e c z k).hessian j i (pairToArrow.symm x) =
      thirdComponent (fun q ↦ K.indicator (P.H q))
        (K.indicator P.N) (K.indicator P.Q) k j i x := by
  dsimp only
  have H := ofLocalUpperWeakFiniteJet_eq_on_plateau P.localJet P.cutoff
    P.cutoff_smooth P.cutoff_compact P.cutoff_support [k] (by norm_num)
      (HalfSpaceWithinApprox.open_upper_subset (P.core_upper hx))
      (P.cutoff_one x hx)
  simpa [RootData.TangentialGrandchildPackage.state, pairState, boundaryJet]
    using H.2.2 j i

/-- Every reflected successor has compactly supported value, gradient and
Hessian representatives. -/
theorem RootData.TangentialGrandchildPackage.state_value_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k : Fin 2) :
    HasCompactSupport (P.state e c z k).value := by
  have hc := ofLocalUpperWeakFiniteJet_value_hasCompactSupport P.localJet
    P.cutoff P.cutoff_smooth P.cutoff_compact P.cutoff_support [k]
      (by norm_num)
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

theorem RootData.TangentialGrandchildPackage.state_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k j : Fin 2) :
    HasCompactSupport ((P.state e c z k).gradient j) := by
  have hc := ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport P.localJet
    P.cutoff P.cutoff_smooth P.cutoff_compact P.cutoff_support [k]
      (by norm_num) j
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

theorem RootData.TangentialGrandchildPackage.state_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    (P : data.TangentialGrandchildPackage) (k j i : Fin 2) :
    HasCompactSupport ((P.state e c z k).hessian j i) := by
  have hc := ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport P.localJet
    P.cutoff P.cutoff_smooth P.cutoff_compact P.cutoff_support [k]
      (by norm_num) j i
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_tangentialGrandchildPackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_tangentialGrandchildPackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_value

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_gradient

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_hessian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_hessian

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_value_hasCompactSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.TangentialGrandchildPackage.state_value_hasCompactSupport

end AxiomCheck
