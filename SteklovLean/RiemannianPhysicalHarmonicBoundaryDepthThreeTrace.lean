module

public import SteklovLean.RiemannianPhysicalHarmonicBoundaryDepthThreeSourcePackage

@[expose] public section

/-!
# Compact representatives and the pure tangential trace at depth three

The eight reflected depth-three states are compactly supported because they
are obtained from one compact reflection cutoff.  Hence each state has the
canonical one-sided `H²` approximation.  For the pure tangential word
`[1, 1, 1]`, trace locality identifies its value trace with the tangential
trace of the localized depth-two state, and that trace is zero.
-/

noncomputable section

open Bundle Manifold MeasureTheory Module Set Filter Metric
open scoped ContDiff Manifold Topology ENNReal

namespace SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

open FullChartAffineWeakJet AffineHaarWeakTransport
open HalfSpaceW22Extension HalfSpaceW22SeamClosure
open HalfSpacePairNormalGainTransport
open HalfSpaceInwardMollifier HalfSpaceBoundaryLimits
open HalfSpaceLocalWeakFiniteJet HalfSpaceBoundaryH3FiniteJet
open HalfSpaceUpperGreenGlobalWeakState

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

/-- Every depth-three reflected state has compactly supported value. -/
theorem RootData.DepthThreePackage.state_value_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    HasCompactSupport (D.state e c z parent k next).value := by
  have hc := ofLocalUpperWeakFiniteJet_value_hasCompactSupport
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [next]
      (by norm_num)
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- Every depth-three reflected state has compactly supported gradient. -/
theorem RootData.DepthThreePackage.state_gradient_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j : Fin 2) :
    HasCompactSupport ((D.state e c z parent k next).gradient j) := by
  have hc := ofLocalUpperWeakFiniteJet_gradient_hasCompactSupport
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [next]
      (by norm_num) j
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- Every depth-three reflected state has compactly supported Hessian. -/
theorem RootData.DepthThreePackage.state_hessian_hasCompactSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (parent k next j i : Fin 2) :
    HasCompactSupport ((D.state e c z parent k next).hessian j i) := by
  have hc := ofLocalUpperWeakFiniteJet_hessian_hasCompactSupport
    (D.family.commonLocalJet e c z parent k)
    D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [next]
      (by norm_num) j i
  exact hc.comp_homeomorph pairToArrow.toHomeomorph

/-- One compact set contains the odd tangential first jet of any selected
depth-three state. -/
theorem RootData.DepthThreePackage.exists_tangentialOddSupport
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :
    let child := transportedState (D.state e c z parent k next)
    ∃ K : Set CoordinatePlane, IsCompact K ∧
      ∀ᵐ x ∂(volume : Measure CoordinatePlane), x ∉ K →
        HalfSpaceDirichletOddExtension.oddExtendValue
            (child.gradient 1) x = 0 ∧
          ∀ j, HalfSpaceDirichletOddExtension.oddExtendFirst
            (fun i ↦ child.hessian 1 i) j x = 0 := by
  dsimp only
  let child := transportedState (D.state e c z parent k next)
  let V := HalfSpaceDirichletOddExtension.oddExtendValue (child.gradient 1)
  let G := HalfSpaceDirichletOddExtension.oddExtendFirst
    (fun i ↦ child.hessian 1 i)
  have hV : HasCompactSupport V :=
    HalfSpaceDirichletOddExtension.oddExtendValue_hasCompactSupport
      (transportedState_gradient_hasCompactSupport
        (D.state e c z parent k next)
        (D.state_gradient_hasCompactSupport e c z parent k next) 1)
  have hG (j : Fin 2) : HasCompactSupport (G j) :=
    HalfSpaceDirichletOddExtension.oddExtendFirst_hasCompactSupport
      (fun i ↦ transportedState_hessian_hasCompactSupport
        (D.state e c z parent k next)
        (D.state_hessian_hasCompactSupport e c z parent k next) 1 i) j
  let K := tsupport V ∪ tsupport (G 0) ∪ tsupport (G 1)
  have hK : IsCompact K := (hV.union (hG 0)).union (hG 1)
  refine ⟨K, hK, .of_forall fun x hx ↦ ?_⟩
  have hxV : x ∉ tsupport V := fun hmem ↦ hx (Or.inl (Or.inl hmem))
  have hxG0 : x ∉ tsupport (G 0) := fun hmem ↦ hx (Or.inl (Or.inr hmem))
  have hxG1 : x ∉ tsupport (G 1) := fun hmem ↦ hx (Or.inr hmem)
  refine ⟨image_eq_zero_of_notMem_tsupport hxV, ?_⟩
  intro j
  fin_cases j
  · exact image_eq_zero_of_notMem_tsupport hxG0
  · exact image_eq_zero_of_notMem_tsupport hxG1

/-- Canonical one-sided `H²` approximation of any retained depth-three
state in physical arrow coordinates. -/
def RootData.DepthThreePackage.interiorApprox
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) (parent k next : Fin 2) :=
  HalfSpaceGlobalWeakH2InteriorApprox.toInteriorApprox
    (transportedState (D.state e c z parent k next))
    (transportedState_value_hasCompactSupport
      (D.state e c z parent k next)
      (D.state_value_hasCompactSupport e c z parent k next))

/-- The pure tangential depth-three state retains homogeneous Dirichlet
data. -/
theorem RootData.DepthThreePackage.tangential_valueTrace_zero
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P) :
    valueTrace (D.interiorApprox e c z 1 1 1) =ᵐ[volume]
      (0 : ℝ → ℝ) := by
  let base := P.grandchildInteriorApprox e c z 1 1
  let Q := toUpperGreenW22Data base
  let Qchi := HalfSpaceGreenCompactCutoff.of_compact Q D.cutoff
    D.cutoff_smooth D.cutoff_compact
  have htrace :
      valueTrace (D.interiorApprox e c z 1 1 1) =ᵐ[volume]
        Qchi.firstTrace 1 := by
    have H := HalfSpaceTraceLocality.trace_ae_eq_on_of_green
      ((toUpperGreenW22Data
        (D.interiorApprox e c z 1 1 1)).valueTrace_memLp)
      (Qchi.firstTrace_memLp 1)
      (fun φ hφ hφc ↦ by
        have hgreen := (toUpperGreenW22Data
          (D.interiorApprox e c z 1 1 1)).firstGreen 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      (fun φ hφ hφc ↦ by
        have hgreen := Qchi.secondGreen 1 0 φ hφ hφc
        simpa only [ite_true] using hgreen)
      isOpen_univ
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          (D.family.commonLocalJet e c z 1 1)
          D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [1]
            (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet
          (D.family.commonLocalJet e c z 1 1)
          D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [1]
          (by norm_num)).value (pairToArrow (pairToArrow.symm x)) =
            HalfSpaceGreenMultiplier.mulFirst D.cutoff
              (transportedState (P.state e c z 1 1)).value
              (transportedState (P.state e c z 1 1)).gradient 1 x
        rw [pairToArrow.apply_symm_apply, H.1,
          localizedJet_boundaryJet_tangential])
      (by
        filter_upwards [ae_restrict_mem measurableSet_upperHalfPlane] with x hx
        intro _hxuniv
        have H := ofLocalUpperWeakFiniteJet_eq_on_upper
          (D.family.commonLocalJet e c z 1 1)
          D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [1]
            (by norm_num) hx
        change (ofLocalUpperWeakFiniteJet
          (D.family.commonLocalJet e c z 1 1)
          D.cutoff D.cutoff_smooth D.cutoff_compact D.cutoff_support [1]
          (by norm_num)).gradient 0 (pairToArrow (pairToArrow.symm x)) =
            HalfSpaceGreenMultiplier.mulSecond D.cutoff
              (transportedState (P.state e c z 1 1)).value
              (transportedState (P.state e c z 1 1)).gradient
              (transportedState (P.state e c z 1 1)).hessian 1 0 x
        rw [pairToArrow.apply_symm_apply, H.2.1 0,
          localizedJet_boundaryJet_normal_tangential])
    exact H.mono fun t ht ↦ ht (mem_univ _)
  have hbase : valueTrace base =ᵐ[volume] (0 : ℝ → ℝ) :=
    P.tangentialTangentialGrandchild_valueTrace_zero e c z
  have htangent : Q.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) :=
    HalfSpaceGreenTangentialTrace.firstTrace_one_eq_zero_of_valueTrace_eq_zero
      Q hbase
  have hQchi : Qchi.firstTrace 1 =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hbase, htangent] with t hv ht
    change D.cutoff (boundaryPoint t) * Q.firstTrace 1 t +
      fderiv ℝ D.cutoff (boundaryPoint t) (coordinateAxis 1) *
        valueTrace base t = 0
    rw [ht, hv]
    simp
  exact htrace.trans hQchi

/-- The retained full-plane equation for a depth-three state yields the
localized zero-boundary half-plane identity used by the next boundary
energy estimate. -/
theorem RootData.DepthThreePackage.zeroBoundaryEquation
    [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    {f : CoordinatePlane → ℝ} {g : Fin 2 → CoordinatePlane → ℝ}
    {h : Fin 2 → Fin 2 → CoordinatePlane → ℝ}
    {data : RootData e c z (f := f) (g := g) (h := h)}
    {P : data.DepthTwoPackage}
    (D : RootData.DepthThreePackage e c z P)
    (S : RootData.DepthThreeSourcePackage e c z D)
    (parent k next : Fin 2) :
    ∀ φ : CoordinatePlane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ t, φ (boundaryPoint t) = 0) →
      tsupport φ ∩ upperHalfPlane ⊆ S.U →
      (∫ x, ∑ i,
        VariableEllipticWeakDivergence.flux
          (RiemannianCenteredSmoothFluxCoefficients.coefficient
            e c z data.coefficientCutoff)
          (transportedState (D.state e c z parent k next)).gradient i x *
            fderiv ℝ φ x (coordinateAxis i)
        ∂(volume.restrict upperHalfPlane)) =
        ∫ x, S.η x * P.depthThreeSource e c z parent k next x * φ x
          ∂(volume.restrict upperHalfPlane) := by
  let A := RiemannianCenteredSmoothFluxCoefficients.coefficient
    e c z data.coefficientCutoff
  let child := transportedState (D.state e c z parent k next)
  let R : CoordinatePlane → ℝ := fun x ↦
    S.η x * P.depthThreeSource e c z parent k next x
  have hR : MemLp R 2 (volume.restrict upperHalfPlane) := by
    simpa only [R] using (S.sourceApprox parent k next).value_memLp
  have Hboundary :=
    HalfSpaceLocalFluxDivergence.zeroBoundary_of_fullPlane_interior_poisson_equation
      (toUpperGreenW22Data (D.interiorApprox e c z parent k next))
      A
      (fun i j ↦ (RiemannianCenteredSmoothFluxCoefficients.contDiffOn_coefficient
        e c z data.center_boundary data.coefficientCutoff_smooth
          data.coefficientSupport_chart i j).of_le (by norm_num))
      (RiemannianCenteredSmoothFluxCoefficients.hasCompactSupport_coefficient
        e c z data.coefficientCutoff_compact)
      R hR S.U_open (by
        intro φ hφ hφc hφsupport
        have H := D.equation e c z parent k next φ
          (hφ.of_le (by norm_num)) hφc
          (hφsupport.trans S.U_core)
        have hsource :
            (fun x ↦ P.depthThreeSource e c z parent k next x * φ x) =
              (fun x ↦ S.η x *
                P.depthThreeSource e c z parent k next x * φ x) := by
          funext x
          by_cases hx : x ∈ tsupport φ
          · have hxU := hφsupport hx
            have hone := (S.η_one x hxU.1).self_of_nhds
            rw [hone]
            ring
          · have hzero : φ x = 0 := by
              by_contra hne
              exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
            simp [hzero]
        rw [hsource] at H
        simpa only [A, child, R,
          VariableEllipticWeakDivergence.flux, Finset.sum_mul] using H.2.2)
  intro φ hφ hφc hφzero hφsupport
  simpa only [A, child, R, VariableEllipticWeakDivergence.flux,
    Finset.sum_mul] using Hboundary φ hφ hφc hφzero hφsupport

end SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot

section AxiomCheck

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.tangential_valueTrace_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.tangential_valueTrace_zero

/-- info: 'SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.zeroBoundaryEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.RiemannianPhysicalHarmonicBoundaryRetainedRoot.RootData.DepthThreePackage.zeroBoundaryEquation

end AxiomCheck
