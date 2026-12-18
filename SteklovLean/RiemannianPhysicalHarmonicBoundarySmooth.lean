module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryFiniteJetH3ClosureSuccessor
public import SteklovLean.VariableEllipticWeakJetAllOrders
public import SteklovLean.HalfSpaceLocalWeakSmooth

@[expose] public section

/-!
# Boundary smoothness from the arbitrary finite physical jet tower

This file connects the level-indexed boundary bootstrap to the ordinary
scalar weak jets consumed by the finite Sobolev endpoint.  The construction
keeps the order-zero representative literally equal to the transported base
state; the higher slots are read from the absolute gradient jet retained by
the boundary expression invariant.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology BigOperators

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport HalfSpaceLocalWeakFiniteJet
open HalfSpaceFiniteReflectionSobolev AffineHaarWeakTransport
open FullChartAffineWeakJet
open VariableEllipticWeakJetState VariableEllipticWeakJetLevel
open VariableEllipticWeakJetLevelAssembly
open VariableEllipticWeakJetAllOrders

set_option autoImplicit false

/-- Read the retained absolute gradient jet as an ordinary scalar jet in
physical arrow coordinates.  The empty word is the original transported
base state, so different finite stages have definitionally the same root. -/
def BoundaryExpressionLevelInvariant.physicalScalarJet
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (_invariant : BoundaryExpressionLevelInvariant n a baseState U root level) :
    List (Fin 2) → CoordinatePlane → ℝ :=
  fun directions ↦
    VariableEllipticWeakJetAllOrders.scalarJet root.jetData directions ∘
      pairToArrow.symm

@[simp] theorem BoundaryExpressionLevelInvariant.physicalScalarJet_nil
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level) :
    invariant.physicalScalarJet [] = (transportedState baseState).value := by
  rfl

/-- Every finite boundary stage supplies an ordinary scalar weak jet through
two orders beyond its level.  Global `L²` control of the high slots is the
retained `root_memLp` invariant; weak edges are transported from pair to
physical coordinates without changing the local domain. -/
theorem BoundaryExpressionLevelInvariant.localUpperWeakFiniteJet
    {n : ℕ} {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {U : Set CoordinatePlane}
    {root : FiniteGradientLevelData n (Basis.finTwoProd ℝ) baseState
      (pairToArrow.symm '' U)}
    {level : Level volume coordinateAxis n}
    (invariant : BoundaryExpressionLevelInvariant n a baseState U root level) :
    LocalUpperWeakFiniteJet (n + 2) U invariant.physicalScalarJet where
  memLp directions hlength := by
    by_cases hdirections : directions = []
    · subst directions
      exact (transportedState baseState).value_memLp.restrict upperHalfPlane
    · rw [show invariant.physicalScalarJet directions =
          root.jetData.jet (directions.getLast hdirections)
              directions.dropLast ∘ pairToArrow.symm by
          simp [BoundaryExpressionLevelInvariant.physicalScalarJet,
            VariableEllipticWeakJetAllOrders.scalarJet, hdirections]]
      apply invariant.physicalRoot_memLp
      rw [List.length_dropLast]
      omega
  weak directions q hlength := by
    have Hpair := VariableEllipticWeakJetAllOrders.scalarJet_weak
      root.jetData q directions hlength
    have Harrow := LinearWeakHarmonicTransport.weak_graph
      (volume : Measure (ℝ × ℝ)) (volume : Measure CoordinatePlane)
      pairToArrow Hpair
    simpa only [BoundaryExpressionLevelInvariant.physicalScalarJet,
      pairToArrow_finTwoProd, ContinuousLinearEquiv.image_symm_image] using
        Harrow

/-- A family of finite boundary-regularity stages at increasing depths feeds
the shrinking-neighbourhood Sobolev endpoint.  All stage roots are literally
the same transported base state; no compatibility of the higher finite jets
across different orders is required. -/
theorem contDiffWithinAt_infty_of_boundaryRegularityStages
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {center : CoordinatePlane}
    (stages : ∀ order : ℕ,
      BoundaryRegularityStage (5 + 2 * (order + 1)) a baseState center)
    (chi : ℕ → CoordinatePlane → ℝ)
    (hchi : ∀ n, ContDiff ℝ ∞ (chi n))
    (hchic : ∀ n, HasCompactSupport (chi n))
    (hchiV : ∀ n,
      tsupport (chi n) ∩ openUpperHalfPlane ⊆ (stages n).U)
    (x : EuclideanPlane)
    (hxUpper : x ∈ HalfSpaceFiniteReflectionSobolev.euclideanUpperHalfPlane)
    (O : ℕ → Set EuclideanPlane) (hO : ∀ n, IsOpen (O n))
    (hxO : ∀ n, x ∈ O n)
    (psi : ℕ → EuclideanPlane → ℝ)
    (hpsi : ∀ n, ContDiff ℝ ∞ (psi n))
    (hpsic : ∀ n, HasCompactSupport (psi n))
    (hpsione : ∀ n y, y ∈ O n → psi n y = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hroot : ∀ n,
      (fun y ↦ chi n ((affine planeEquiv 0).symm y) *
        (transportedState baseState).value
          ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict
            (O n ∩ HalfSpaceFiniteReflectionSobolev.euclideanUpperHalfPlane)] r) :
    ContDiffWithinAt ℝ ∞ r
      HalfSpaceFiniteReflectionSobolev.euclideanUpperHalfPlane x := by
  let V : ℕ → Set CoordinatePlane := fun n ↦ (stages n).U
  let jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ (stages n).invariant.physicalScalarJet
  have hjetRoot : ∀ n, jet n [] = (transportedState baseState).value := by
    intro n
    simp [jet]
  have hdata : ∀ n,
      LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n) := by
    intro n
    exact (stages n).invariant.localUpperWeakFiniteJet.mono (by omega)
  exact HalfSpaceLocalWeakSmooth.contDiffWithinAt_infty_of_local_upper_weak_jets_varying
    (transportedState baseState).value V jet hjetRoot hdata chi hchi hchic
      hchiV x hxUpper O hO hxO psi hpsi hpsic hpsione r hr hroot

/-- The retained seam-crossing carriers automatically provide all shrinking
cutoffs.  The first finite jet constructs the common continuous
representative, so neither plateaux nor a representative are inputs. -/
theorem exists_contDiffWithinAt_infty_of_boundaryRegularityStages
    {a : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {baseState : GlobalWeakH2State volume (Basis.finTwoProd ℝ)}
    {center : CoordinatePlane}
    (stages : ∀ order : ℕ,
      BoundaryRegularityStage (5 + 2 * (order + 1)) a baseState center)
    (hcenterUpper : center ∈ upperHalfPlane) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) center ∈ O ∧ Continuous r ∧
      (fun y ↦ (transportedState baseState).value
        ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) center) := by
  let V : ℕ → Set CoordinatePlane := fun n ↦ (stages n).U
  let W : ℕ → Set CoordinatePlane := fun n ↦ (stages n).package.carrier
  let jet : ℕ → List (Fin 2) → CoordinatePlane → ℝ :=
    fun n ↦ (stages n).invariant.physicalScalarJet
  have hjetRoot : ∀ n, jet n [] = (transportedState baseState).value := by
    intro n
    simp [jet]
  have hdata : ∀ n,
      LocalUpperWeakFiniteJet (2 * (n + 1)) (V n) (jet n) := by
    intro n
    exact (stages n).invariant.localUpperWeakFiniteJet.mono (by omega)
  apply HalfSpaceLocalWeakSmooth.exists_contDiffWithinAt_infty_of_local_upper_weak_jets
    (transportedState baseState).value V W jet hjetRoot hdata center
  · exact fun n ↦ (stages n).package.carrier_open
  · exact fun n ↦ (stages n).package.center_mem_carrier
  · intro n q hq
    exact (stages n).core_subset ((stages n).package.carrier_upper hq)
  · exact hcenterUpper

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

/-- Choose, independently for every requested Sobolev order, the finite
boundary stage produced by the geometric depth-four package.  The domains
may shrink with the order. -/
noncomputable def RootData.DepthFourPackage.boundaryRegularityStages
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) (order : ℕ) :
    BoundaryRegularityStage (5 + 2 * (order + 1))
      (RiemannianCenteredSmoothFluxCoefficients.coefficient
        e c z data.coefficientCutoff) data.state (T z) :=
  Classical.choice (F.exists_boundaryRegularityStage e c z (2 * (order + 1)))

/-- The arbitrary-order geometric boundary construction reaches the
shrinking-neighbourhood Sobolev endpoint.  The remaining arguments are only
the local cutoffs/continuous representative used to state the desired germ. -/
theorem RootData.DepthFourPackage.contDiffWithinAt_infty_of_regularityStages
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D)
    (chi : ℕ → CoordinatePlane → ℝ)
    (hchi : ∀ n, ContDiff ℝ ∞ (chi n))
    (hchic : ∀ n, HasCompactSupport (chi n))
    (hchiV : ∀ n, tsupport (chi n) ∩ openUpperHalfPlane ⊆
      (F.boundaryRegularityStages e c z n).U)
    (x : EuclideanPlane) (hxUpper : x ∈ euclideanUpperHalfPlane)
    (O : ℕ → Set EuclideanPlane) (hO : ∀ n, IsOpen (O n))
    (hxO : ∀ n, x ∈ O n)
    (psi : ℕ → EuclideanPlane → ℝ)
    (hpsi : ∀ n, ContDiff ℝ ∞ (psi n))
    (hpsic : ∀ n, HasCompactSupport (psi n))
    (hpsione : ∀ n y, y ∈ O n → psi n y = 1)
    (r : EuclideanPlane → ℝ) (hr : Continuous r)
    (hroot : ∀ n,
      (fun y ↦ chi n ((affine planeEquiv 0).symm y) *
        (transportedState data.state).value
          ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O n ∩ euclideanUpperHalfPlane)] r) :
    ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane x := by
  exact contDiffWithinAt_infty_of_boundaryRegularityStages
    (fun n ↦ F.boundaryRegularityStages e c z n)
      chi hchi hchic hchiV x hxUpper O hO hxO psi hpsi hpsic hpsione
      r hr hroot

/-- The geometric arbitrary-order tower constructs its own smooth Euclidean
germ at the represented boundary coordinate. -/
theorem RootData.DepthFourPackage.exists_contDiffWithinAt_infty_of_regularityStages
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f₀) (g := g₀) (h := h₀)}
    {P : data.DepthTwoPackage} {D : RootData.DepthThreePackage e c z P}
    (F : RootData.DepthFourPackage e c z D) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) (T z) ∈ O ∧ Continuous r ∧
      (fun y ↦ (transportedState data.state).value
        ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) (T z)) := by
  apply exists_contDiffWithinAt_infty_of_boundaryRegularityStages
    (fun n ↦ F.boundaryRegularityStages e c z n)
  have hzRange : z ∈ range I := by
    have hzBoundary := data.center_boundary
    rw [(ModelWithCorners.isClosed_range I).frontier_eq] at hzBoundary
    exact hzBoundary.1
  exact HalfSpaceEnergyLift.center_mem_upper e z data.center_boundary hzRange

/-- The retained geometric root already contains enough information to build
all finite recursion packages.  Choosing those packages internally gives a
smooth boundary germ for the root scalar without exposing any intermediate
depth-two, depth-three, or depth-four witness. -/
theorem RootData.exists_contDiffWithinAt_infty
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀)) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) (T z) ∈ O ∧ Continuous r ∧
      (fun y ↦ (transportedState data.state).value
        ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) (T z)) := by
  obtain ⟨P⟩ := data.exists_depthTwoPackage e c z
  obtain ⟨D⟩ := P.exists_depthThreePackage e c z
  obtain ⟨F⟩ := D.exists_depthFourPackage e c z
  exact F.exists_contDiffWithinAt_infty_of_regularityStages e c z

/-- Article-facing form of the root endpoint.  After shrinking to the
seam-crossing carrier stored in `RootData`, the compact reflected state is
literally the original coordinate scalar `f₀` on the upper half-plane. -/
theorem RootData.exists_contDiffWithinAt_infty_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀)) :
    ∃ (r : EuclideanPlane → ℝ) (O : Set EuclideanPlane),
      IsOpen O ∧ (affine planeEquiv 0) (T z) ∈ O ∧ Continuous r ∧
      (fun y ↦ f₀ ((affine planeEquiv 0).symm y)) =ᵐ[
          volume.restrict (O ∩ euclideanUpperHalfPlane)] r ∧
      ContDiffWithinAt ℝ ∞ r euclideanUpperHalfPlane
        ((affine planeEquiv 0) (T z)) := by
  obtain ⟨r, O, hO, hzO, hr, hroot, hsmooth⟩ :=
    data.exists_contDiffWithinAt_infty e c z
  let A := affine planeEquiv 0
  let C := A '' data.coreCarrier
  let O' := O ∩ C
  have hC : IsOpen C := A.isOpenMap data.coreCarrier data.coreCarrier_open
  have hcenterC : A (T z) ∈ C :=
    ⟨T z, data.center_mem_coreCarrier, rfl⟩
  have hO' : IsOpen O' := hO.inter hC
  have hcenterO' : A (T z) ∈ O' := ⟨hzO, hcenterC⟩
  refine ⟨r, O', hO', hcenterO', hr, ?_, hsmooth⟩
  have hsub : O' ∩ euclideanUpperHalfPlane ⊆
      O ∩ euclideanUpperHalfPlane := by
    intro y hy
    exact ⟨hy.1.1, hy.2⟩
  have hroot' := hroot.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hvalue :
      (fun y ↦ f₀ (A.symm y)) =ᵐ[
        volume.restrict (O' ∩ euclideanUpperHalfPlane)]
          (fun y ↦ (transportedState data.state).value (A.symm y)) := by
    have hAq : Measure.QuasiMeasurePreserving A.symm
        (volume : Measure EuclideanPlane)
        (volume : Measure CoordinatePlane) := by
      refine ⟨A.symm.continuous.measurable, ?_⟩
      have hsymm : (A.symm : EuclideanPlane → CoordinatePlane) =
          affine planeEquiv.symm 0 := by
        funext y
        simp only [A, affine_symm_apply, affine_apply, sub_zero,
          add_zero]
      rw [hsymm, AffineHaarWeakTransport.map_affine
        (volume : Measure EuclideanPlane) (volume : Measure CoordinatePlane)
          planeEquiv.symm 0]
      exact Measure.smul_absolutelyContinuous
    have hstrict : ∀ᵐ y ∂(volume : Measure EuclideanPlane),
        A.symm y ∈ upperHalfPlane → A.symm y ∈ openUpperHalfPlane := by
      have hcoord : ∀ᵐ x ∂(volume : Measure CoordinatePlane),
          x ∈ upperHalfPlane → x ∈ openUpperHalfPlane :=
        upperHalfPlane_ae_eq_openUpperHalfPlane.mono
          (fun _ hx hupper ↦ hx.mp hupper)
      exact QuasiMeasurePreserving.ae hAq hcoord
    filter_upwards [ae_restrict_of_ae hstrict, ae_restrict_mem
      (hO'.measurableSet.inter measurableSet_euclideanUpperHalfPlane)]
      with y hyStrict hy
    have hyCarrier : A.symm y ∈ data.coreCarrier := by
      rcases hy.1.2 with ⟨x, hx, hxy⟩
      subst y
      simpa only [Homeomorph.symm_apply_apply] using hx
    have hyUpper : A.symm y ∈ upperHalfPlane :=
      affine_planeEquiv_symm_mem_upper hy.2
    have hyOpenUpper : A.symm y ∈ openUpperHalfPlane := hyStrict hyUpper
    have hyCore : A.symm y ∈ data.core :=
      data.coreCarrier_upper ⟨hyCarrier, hyOpenUpper⟩
    change f₀ (A.symm y) = data.state.value (pairToArrow.symm (A.symm y))
    exact (data.state_value (A.symm y) hyCore).symm
  exact hvalue.trans hroot'

/-- Remove the auxiliary centering and norm-changing coordinates from the
boundary bootstrap.  Once the original coordinate scalar is continuous, its
almost-everywhere identification with the smooth centered germ is pointwise;
pulling that germ back by the affine centering proves smoothness in the raw
manifold-chart coordinates. -/
theorem RootData.contDiffWithinAt_infty_value_uncentered
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    (hf₀ : Continuous f₀) :
    ContDiffWithinAt ℝ ∞ (fun y : E ↦ f₀ (T y)) (range I) z := by
  obtain ⟨r, O, hO, hzO, hr, hroot, hsmooth⟩ :=
    data.exists_contDiffWithinAt_infty_value e c z
  let A := affine planeEquiv 0
  let B : E → EuclideanPlane := fun y ↦ A (T y)
  have hA : ContDiff ℝ ∞ A :=
    planeEquiv.contDiff.add contDiff_const
  have hT : ContDiff ℝ ∞ T :=
    (coordinateFrame e).contDiff.add contDiff_const
  have hB : ContDiff ℝ ∞ B := hA.comp hT
  have hBmap : MapsTo B (range I) euclideanUpperHalfPlane := by
    intro y hy
    apply affine_planeEquiv_mem_euclideanUpper
    exact HalfSpaceEnergyLift.center_mem_upper e z data.center_boundary hy
  have hcenteredContinuous : Continuous (fun y ↦ f₀ (A.symm y)) :=
    hf₀.comp A.symm.continuous
  have heq : Set.EqOn (fun y ↦ f₀ (A.symm y)) r
      (O ∩ euclideanUpperHalfPlane) :=
    Measure.eqOn_of_ae_eq hroot hcenteredContinuous.continuousOn
      hr.continuousOn (open_inter_upper_subset_closure_interior hO)
  have hsmoothPull : ContDiffWithinAt ℝ ∞ (r ∘ B) (range I) z :=
    hsmooth.comp z hB.contDiffWithinAt hBmap
  apply hsmoothPull.congr_of_eventuallyEq
  · have hzBO : z ∈ B ⁻¹' O := by
      change B z ∈ O
      exact hzO
    have hBO : ∀ᶠ y in nhdsWithin z (range I), B y ∈ O :=
      Filter.Eventually.filter_mono inf_le_left
        ((hO.preimage hB.continuous).mem_nhds hzBO)
    filter_upwards [hBO, self_mem_nhdsWithin] with y hyO hyRange
    have hyUpper : B y ∈ euclideanUpperHalfPlane := hBmap hyRange
    have heqY := heq ⟨hyO, hyUpper⟩
    change f₀ (T y) = r (B y)
    simpa only [B, A, Homeomorph.symm_apply_apply] using heqY
  · have hzRange : z ∈ range I := by
      have hzb := data.center_boundary
      rw [(ModelWithCorners.isClosed_range I).frontier_eq] at hzb
      exact hzb.1
    have hzUpper : B z ∈ euclideanUpperHalfPlane := hBmap hzRange
    have heqZ := heq ⟨hzO, hzUpper⟩
    change f₀ (T z) = r (B z)
    simpa only [B, A, Homeomorph.symm_apply_apply] using heqZ

/-- Manifold-facing endpoint of the retained boundary bootstrap.  An exact
chart reading identifies the continuous root scalar with a physical
function; the uncentered germ then proves that physical function smooth at
the represented boundary point. -/
theorem RootData.contMDiffAt_value
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f₀ : CoordinatePlane → ℝ} {g₀ : Fin 2 → CoordinatePlane → ℝ}
    {h₀ : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    (data : RootData e c z (f := f₀) (g := g₀) (h := h₀))
    (hf₀ : Continuous f₀) (u : M → ℝ) (q : M)
    (hq : q ∈ (extChartAt I c).source)
    (hqz : extChartAt I c q = z)
    (hread : ∀ y ∈ (extChartAt I c).target,
      u ((extChartAt I c).symm y) = f₀ (T y)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u q := by
  have hsmooth := data.contDiffWithinAt_infty_value_uncentered e c z hf₀
  have hq' : q ∈ (chartAt (EuclideanHalfSpace 2) c).source := by
    rw [← extChartAt_source I c]
    exact hq
  apply (contMDiffAt_iff_source_of_mem_source
    (I' := 𝓘(ℝ, ℝ)) (x := c) hq').2
  have hqTarget : extChartAt I c q ∈ (extChartAt I c).target :=
    (extChartAt I c).map_source hq
  have hqOpenTarget : extChartAt I c q ∈
      (ModelWithCorners.symm I : E → EuclideanHalfSpace 2) ⁻¹'
        (chartAt (EuclideanHalfSpace 2) c).target := by
    rw [extChartAt_target] at hqTarget
    exact hqTarget.1
  have hopenTarget : IsOpen
      ((ModelWithCorners.symm I : E → EuclideanHalfSpace 2) ⁻¹'
        (chartAt (EuclideanHalfSpace 2) c).target) :=
    (chartAt (EuclideanHalfSpace 2) c).open_target.preimage
      (ModelWithCorners.continuous_symm I)
  have htarget : ∀ᶠ y in nhdsWithin (extChartAt I c q) (range I),
      y ∈ (extChartAt I c).target :=
    by
      filter_upwards [Filter.Eventually.filter_mono inf_le_left
        (hopenTarget.mem_nhds hqOpenTarget), self_mem_nhdsWithin] with y hyOpen hyRange
      rw [extChartAt_target]
      exact ⟨hyOpen, hyRange⟩
  have hsmoothAt : ContDiffWithinAt ℝ ∞
      (fun y : E ↦ f₀ (T y)) (range I) (extChartAt I c q) := by
    rw [hqz]
    exact hsmooth
  apply ContDiffWithinAt.contMDiffWithinAt
  apply hsmoothAt.congr_of_eventuallyEq
  · filter_upwards [htarget] with y hy
    exact hread y hy
  · exact hread (extChartAt I c q) hqTarget

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.localUpperWeakFiniteJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.BoundaryExpressionLevelInvariant.localUpperWeakFiniteJet

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.contDiffWithinAt_infty_of_boundaryRegularityStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.contDiffWithinAt_infty_of_boundaryRegularityStages

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.contDiffWithinAt_infty_of_regularityStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.contDiffWithinAt_infty_of_regularityStages

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_contDiffWithinAt_infty_of_regularityStages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthFourPackage.exists_contDiffWithinAt_infty_of_regularityStages

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_contDiffWithinAt_infty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_contDiffWithinAt_infty

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_contDiffWithinAt_infty_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.exists_contDiffWithinAt_infty_value

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.contDiffWithinAt_infty_value_uncentered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.contDiffWithinAt_infty_value_uncentered

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.contMDiffAt_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.contMDiffAt_value

end AxiomCheck
