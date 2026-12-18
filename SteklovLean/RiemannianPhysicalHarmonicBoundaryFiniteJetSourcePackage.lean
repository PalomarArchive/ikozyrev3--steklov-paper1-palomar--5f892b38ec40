module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthFiveSource
public import SteklovLean.HalfSpaceEnergyCutoff
public import SteklovLean.HalfSpaceLocalFluxDivergence

@[expose] public section

/-!
# Localized source package for the arbitrary reflection level

Every `BoundaryReflectionPackage` has one common seam carrier and core, so
the energy cutoff can be chosen independently of the word length.  The
depth-five recursive source jet instantiates this generic cutoff with all 32
literal sources at once.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open VariableEllipticWeakJetLevel
open VariableEllipticWeakJetState
open HalfSpaceUpperGreenGlobalWeakState
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-- An arbitrary reflection package admits a single energy cutoff whose
support and plateau lie in its common carrier and equation core. -/
theorem BoundaryReflectionPackage.exists_commonBoundaryEnergyCutoff
    {n : ℕ} {level : Level volume coordinateAxis n}
    {center : CoordinatePlane}
    (package : BoundaryReflectionPackage n level center) :
    ∃ (η : CoordinatePlane → ℝ) (U : Set CoordinatePlane) (C : ℝ),
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ package.carrier ∧
      tsupport η ∩ openUpperHalfPlane ⊆ package.core ∧
      IsOpen U ∧ center ∈ U ∧ U ⊆ package.carrier ∧
      U ∩ openUpperHalfPlane ⊆ package.core ∧
      (∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)) ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1) ∧
      0 < C ∧ ∀ x,
        (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp package.carrier_open
    center package.center_mem_carrier
  let K := Metric.closedBall center (ε / 4)
  let V := Metric.ball center (ε / 2)
  have hK : IsCompact K := isCompact_closedBall (x := center) (r := ε / 4)
  have hV : IsOpen V := Metric.isOpen_ball
  have hKV : K ⊆ V :=
    Metric.closedBall_subset_ball (by linarith : ε / 4 < ε / 2)
  obtain ⟨η, C, hη, hηc, hηV, hηone, hηrange, hC, hηderiv⟩ :=
    HalfSpaceEnergyCutoff.exists_cutoff hK hV hKV
  let U := Metric.ball center (ε / 4)
  have hVcarrier : V ⊆ package.carrier := by
    intro x hx
    apply hball
    exact Metric.ball_subset_ball (by linarith : ε / 2 ≤ ε) hx
  have hUcarrier : U ⊆ package.carrier := by
    intro x hx
    exact hVcarrier
      (Metric.ball_subset_ball (by linarith : ε / 4 ≤ ε / 2) hx)
  refine ⟨η, U, C, hη, hηc, hηV.trans hVcarrier, ?_,
    Metric.isOpen_ball, ?_, hUcarrier, ?_, ?_, hηrange, hC, hηderiv⟩
  · exact fun x hx ↦ package.carrier_upper
      ⟨hVcarrier (hηV hx.1), hx.2⟩
  · rw [Metric.mem_ball]
    simpa only [dist_self] using (show 0 < ε / 4 by positivity)
  · exact fun x hx ↦ package.carrier_upper ⟨hUcarrier hx.1, hx.2⟩
  · intro x hx
    exact hηone x (Metric.ball_subset_closedBall hx)

/-- Word-independent data consumed by the boundary energy estimate: one
cutoff and a localized first approximation for every source in a finite
family. -/
structure BoundaryEnergySourcePackage
    (ι : Type*) (center : CoordinatePlane)
    (carrier core : Set CoordinatePlane)
    (source : ι → CoordinatePlane → ℝ)
    (sourceDerivative : ι → Fin 2 → CoordinatePlane → ℝ) where
  η : CoordinatePlane → ℝ
  U : Set CoordinatePlane
  C : ℝ
  η_smooth : ContDiff ℝ ∞ η
  η_compact : HasCompactSupport η
  support_carrier : tsupport η ⊆ carrier
  support_core : tsupport η ∩ openUpperHalfPlane ⊆ core
  U_open : IsOpen U
  center_mem : center ∈ U
  U_carrier : U ⊆ carrier
  U_core : U ∩ openUpperHalfPlane ⊆ core
  η_one : ∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ)
  η_range : ∀ x, 0 ≤ η x ∧ η x ≤ 1 ∧ η x ^ 2 ≤ 1
  C_pos : 0 < C
  derivative_bound : ∀ x,
    (∑ i : Fin 2, (fderiv ℝ η x (coordinateAxis i)) ^ 2) ≤ C
  sourceApprox : ∀ index,
    HalfSpaceWeakFirstApprox.Approx
      (fun x ↦ η x * source index x)
      (fun q x ↦ η x * sourceDerivative index q x +
        source index x * fderiv ℝ η x (coordinateAxis q))

/-- A retained whole-plane equation plus a localized `L²` source
approximation yields the zero-boundary half-plane equation used by the
geometric energy estimate.  This statement is independent of word depth. -/
theorem BoundaryLocalEquationFirstJet.zeroBoundaryEquation
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {state : GlobalWeakH2State volume coordinateAxis}
    {core : Set CoordinatePlane}
    (data : BoundaryLocalEquationFirstJet a state core)
    (hvalueCompact : HasCompactSupport state.value)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) upperHalfPlane)
    (hac : ∀ i j, HasCompactSupport (a i j))
    (η : CoordinatePlane → ℝ) {U : Set CoordinatePlane}
    (hUopen : IsOpen U) (hUcore : U ∩ openUpperHalfPlane ⊆ core)
    (hηone : ∀ x ∈ U, η =ᶠ[nhds x] fun _ ↦ (1 : ℝ))
    (hsourceMemLp : MemLp (fun x ↦ η x * data.source x) 2
      (volume.restrict upperHalfPlane)) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ U →
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux
          a state.gradient i x * fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, η x * data.source x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  let R : CoordinatePlane → ℝ := fun x ↦ η x * data.source x
  have hR : MemLp R 2 (volume.restrict upperHalfPlane) := by
    simpa only [R] using hsourceMemLp
  have Hboundary :=
    HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation
      (toUpperGreenW22Data
        (HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
          state hvalueCompact))
      a ha hac R hR hUopen (by
        intro φ hφ hφc hφsupport
        have H := data.equation φ (hφ.of_le (by norm_num)) hφc
          (hφsupport.trans hUcore)
        have hsource : (fun x ↦ data.source x * φ x) =
            (fun x ↦ η x * data.source x * φ x) := by
          funext x
          by_cases hx : x ∈ tsupport φ
          · have hxU := hφsupport hx
            have hone := (hηone x hxU.1).self_of_nhds
            rw [hone]
            ring
          · have hzero : φ x = 0 := by
              by_contra hne
              exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
            simp [hzero]
        rw [hsource] at H
        simpa only [R, VariableEllipticWeakDivergence.flux,
          Finset.sum_mul] using H.2.2)
  intro φ hφ hφc hφzero hφsupport
  simpa only [R, VariableEllipticWeakDivergence.flux,
    Finset.sum_mul] using
      Hboundary φ hφ hφc hφzero hφsupport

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

/-- Explicit names for the five historical directions; this is only a
compatibility index for the present depth-five package. -/
structure DepthFiveDirections where
  parent : Fin 2
  k : Fin 2
  next : Fin 2
  last : Fin 2
  newest : Fin 2

def DepthFiveDirections.ofWord (word : DirectionWord 5) :
    DepthFiveDirections where
  parent := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail
      (DirectionWord.tail (DirectionWord.tail word))))
  k := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail (DirectionWord.tail word)))
  next := DirectionWord.head
    (DirectionWord.tail (DirectionWord.tail word))
  last := DirectionWord.head (DirectionWord.tail word)
  newest := DirectionWord.head word

def RootData.DepthFourPackage.depthFiveSourceFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (index : DepthFiveDirections) : CoordinatePlane → ℝ :=
  F.depthFiveSource e c z index.parent index.k index.next index.last
    index.newest

def RootData.DepthFourPackage.depthFiveSourceDerivativeFamily
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (index : DepthFiveDirections) (q : Fin 2) : CoordinatePlane → ℝ :=
  F.depthFivePhysicalSourceExpressionDerivative e c z package hcore
    index.parent index.k index.next index.last index.newest q

/-- The complete depth-five recursive source family has a common localized
energy package. -/
theorem RootData.DepthFourPackage.exists_depthFiveSourcePackage
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core) :
    Nonempty (BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore)) := by
  obtain ⟨η, U, C, hη, hηc, hsupportCarrier, hsupportCore, hU,
    hcenter, hUcarrier, hUcore, hηone, hηrange, hC, hderiv⟩ :=
    package.exists_commonBoundaryEnergyCutoff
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
      sourceApprox := fun index ↦
        F.boundaryLocalizedDepthFiveSourceApprox e c z package hcore
          index.parent index.k index.next index.last index.newest
          η hη hηc hsupportCore }⟩

/-- Every retained depth-five equation has the localized zero-boundary
half-plane form required by the next geometric energy cycle. -/
theorem RootData.DepthFourPackage.depthFiveZeroBoundaryEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (package : BoundaryReflectionPackage 4
      (transportedLevel (F.level e c z)) (T z))
    (hcore : package.core ⊆ F.core)
    (S : BoundaryEnergySourcePackage DepthFiveDirections (T z)
      package.carrier package.core
      (F.depthFiveSourceFamily e c z)
      (F.depthFiveSourceDerivativeFamily e c z package hcore))
    (word : DirectionWord 5) :
    let index := DepthFiveDirections.ofWord word
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ S.U →
      (∫ x, ∑ i, VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (package.level.state word).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, S.η x * F.depthFiveSourceFamily e c z index x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  let index := DepthFiveDirections.ofWord word
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let pdata := F.depthFiveLocalEquationFirstJet e c z package hcore word
  have hcompact : HasCompactSupport (package.level.state word).value := by
    simpa [BoundaryReflectionPackage.level] using
      package.state_value_hasCompactSupport
        (DirectionWord.tail word) (DirectionWord.head word)
  have hmem : MemLp
      (fun x ↦ S.η x * pdata.source x) 2
      (volume.restrict upperHalfPlane) := by
    have H := (S.sourceApprox index).value_memLp
    simpa [pdata, index, DepthFiveDirections.ofWord,
      RootData.DepthFourPackage.depthFiveSourceFamily,
      RootData.DepthFourPackage.depthFiveLocalEquationFirstJet] using H
  have H := pdata.zeroBoundaryEquation hcompact
    (fun i j ↦
      (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j).of_le (by norm_num))
    (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
      e c z data.coefficientCutoff_compact)
    S.η S.U_open S.U_core S.η_one hmem
  simpa [pdata, index, A, DepthFiveDirections.ofWord,
    RootData.DepthFourPackage.depthFiveSourceFamily,
    RootData.DepthFourPackage.depthFiveLocalEquationFirstJet] using H

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.exists_commonBoundaryEnergyCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryReflectionPackage.exists_commonBoundaryEnergyCutoff

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryLocalEquationFirstJet.zeroBoundaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryLocalEquationFirstJet.zeroBoundaryEquation

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveSourcePackage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_depthFiveSourcePackage

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveZeroBoundaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.depthFiveZeroBoundaryEquation

end AxiomCheck
