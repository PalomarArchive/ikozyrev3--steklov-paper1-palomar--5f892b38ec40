module

public import SteklovLean.ConformalCutoffPrincipalLoad
public import SteklovLean.RiemannianCompactCarrierCompatible
public import SteklovLean.RiemannianCompatibleLocalContinuous
public import SteklovLean.RiemannianCompatibleWeakFlux
public import SteklovLean.FixedHessianZeroTraceContinuous
public import SteklovLean.RiemannianFixedHessianZeroTracePhysicalContinuous
public import SteklovLean.PhysicalC1Patching
public import SteklovLean.MeasureFinite

@[expose] public section

/-!
# The compact weak Poisson correction of the conformal principal family

This file specializes the intrinsic compact zero-Dirichlet Poisson solver to
the smooth filled Laplacian of the literal varying-order cutoff principal
family.  The result retains the sourced weak equation and the local zero
first-trace readings, rather than merely returning an unlabelled weak-W²,²
carrier.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ConformalCutoffPrincipalPoisson

open BoundaryInteriorAtlas
open ConformalCutoffPrincipalLoad
open ConformalGlobalAdmissibleSpace
open ConformalPaperF1
open ConformalSmoothHarmonicSpace
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open HalfSpaceW22Extension
open FinitePunctureValueGluing
open FullChartAffineWeakJet
open HigherOrderPuncturePrincipalParts
open GenuineWeakW22 InvariantWeakW22

private theorem trans_refl_eq :
    (𝓡∂ 2).transContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) =
        (𝓡∂ 2) := by
  apply ModelWithCorners.ext
  · funext x
    rfl
  · funext x
    rfl
  · rw [ModelWithCorners.source_eq, ModelWithCorners.source_eq]
  · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq,
      ModelWithCorners.transContinuousLinearEquiv_range]
    simp

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The concrete semantics retained from a compact zero-Dirichlet Poisson
solve: a genuine weak differential, the sourced physical weak equation, and
zero first-trace readings in every boundary chart. -/
def IsWeakZeroDirichletSolutionFor
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦
      TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    (load f : X → ℝ)
    (G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure I b.addHaar b
  WeakFirstChartSemantics.HasWeakDifferential I b.addHaar b f G ∧
    (∃ (D : CountableChartCover (M := X) I)
      (v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
        b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0
        (by simpa using (Module.finrank_eq_card_basis b)) (D.fullAtlas I)),
      (InvariantWeakW22T.raw I b.addHaar b v.1).fn = f ∧
      (InvariantWeakW22T.raw I b.addHaar b v.1).gradient = G) ∧
    (∀ test : DirichletEnergySeminorm.Test I dA,
      Integrable (fun x ↦ G x
        (ContGrad.grad I (DirichletEnergySeminorm.fn I dA test) x)) dA ∧
      (∫ x, G x (ContGrad.grad I
        (DirichletEnergySeminorm.fn I dA test) x) ∂dA) =
          ∫ x, load x * DirichletEnergySeminorm.fn I dA test x ∂dA) ∧
    ∀ (c : X) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ frontier (range I) → z ∈ (extChartAt I c).target →
      ∃ radius : ℝ, 0 < radius ∧
        let T := AffineHaarWeakTransport.affine
          (coordinateFrame e) (-coordinateFrame e z)
        OriginalCenteredFixedHessian.OnBall
          (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
          (fun i x ↦ InvariantFieldChartLimits.gradientFieldChartReading
            I b c G i (T.symm x))
          (T z) radius ∧
        OriginalRobinFixedH2Regularity.FirstTraceOn
          (fun x ↦ f ((extChartAt I c).symm (T.symm x)))
          (fun _ ↦ 0) (T z) radius

/-- A weak zero-Dirichlet solution together with its actual canonical
Dirichlet-energy element.  The common local reading operator is retained,
agrees with the canonical reading on the smooth test core, and reads the
physical scalar almost everywhere on every compact set. -/
def IsEnergyWeakZeroDirichletSolutionFor
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    (load : X → ℝ)
    (energy : DirichletEnergyCompletion.Space I
      (Pointwise.riemannianMeasure (M := X) I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e)))
    (f : X → ℝ) (G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  IsWeakZeroDirichletSolutionFor I e load f G ∧
    ∃ T : ∀ K : {K : Set X // IsCompact K},
        DirichletEnergyCompletion.Space I dA →L[ℝ]
          Lp ℝ 2 (dA.restrict K.val),
      (∀ K (test : DirichletEnergySeminorm.Test I dA),
        T K (test : DirichletEnergyCompletion.Space I dA) =
          EnergyTestLocalL2.reading I dA K.val K.property test) ∧
      (∀ K : {K : Set X // IsCompact K},
        f =ᵐ[dA.restrict K.val] (T K energy : X → ℝ) ∧
          MemLp f 2 (dA.restrict K.val)) ∧
      MemLp (fun x ↦ ‖G x‖) 2 dA ∧
      ‖energy‖ ^ 2 = ∫ x, ‖G x‖ ^ 2 ∂dA

/-- The retained physical weak gradient has the global `L²` regularity
represented by the canonical Dirichlet-energy element. -/
theorem IsEnergyWeakZeroDirichletSolutionFor.gradient_memLp
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load : X → ℝ}
    {energy : DirichletEnergyCompletion.Space I
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))}
    {f : X → ℝ} {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (h : IsEnergyWeakZeroDirichletSolutionFor I e load energy f G) :
    MemLp (fun x ↦ ‖G x‖) 2
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)) := by
  exact (Classical.choose_spec h.2).2.2.1

/-- The norm of the retained energy element is exactly the physical
Dirichlet integral of its retained weak gradient. -/
theorem IsEnergyWeakZeroDirichletSolutionFor.energy_eq_gradient_integral
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load : X → ℝ}
    {energy : DirichletEnergyCompletion.Space I
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))}
    {f : X → ℝ} {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (h : IsEnergyWeakZeroDirichletSolutionFor I e load energy f G) :
    ‖energy‖ ^ 2 = ∫ x, ‖G x‖ ^ 2
      ∂Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e) := by
  exact (Classical.choose_spec h.2).2.2.2

/-- Every weak solution returned by the compact solver has one honest
continuous representative on the whole physical interior.  The conclusion
is extracted from the retained compatible weak-W²,² carrier, rather than
added as a regularity premise. -/
theorem IsWeakZeroDirichletSolutionFor.exists_continuous_interior
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (h : IsWeakZeroDirichletSolutionFor I e load f G) :
    ∃ r : X → ℝ, ContinuousOn r (I.interior X) ∧
      f =ᵐ[Pointwise.riemannianMeasure I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] r := by
  let b := halfSpaceBasis e
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simpa using (Module.finrank_eq_card_basis b)
  obtain ⟨D, v, hvf, _⟩ := h.2.1
  obtain ⟨r, hr, her⟩ :=
    RiemannianCompatibleLocalContinuous.exists_global_continuous_interior
      I b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0 hE D continuous_const
        (fun _ ↦ zero_lt_one) v
  refine ⟨r, hr, ?_⟩
  have hmeasure : MS.mu0 I b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0 =
      Pointwise.riemannianMeasure I b.addHaar b := by
    change (Pointwise.riemannianMeasure I b.addHaar b).withDensity
      (Pointwise.wt (fun _ : X ↦ (1 : ℝ)) (2 * 0)) = _
    rw [Pointwise.wt_one]
    exact withDensity_one
  rw [hmeasure] at her
  exact Filter.EventuallyEq.of_eq hvf.symm |>.trans her

/-- At every physical boundary coordinate, the retained fixed-Hessian and
zero-trace packet produces an honest continuous local representative of the
weak Poisson scalar.  It agrees almost everywhere with the scalar on a
closed-half-plane neighborhood and vanishes pointwise on the boundary line. -/
theorem IsWeakZeroDirichletSolutionFor.exists_local_continuous_zero_boundary
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (h : IsWeakZeroDirichletSolutionFor I e load f G)
    (c : X) (z : EuclideanSpace ℝ (Fin 2))
    (hz : z ∈ frontier (range I))
    (hzT : z ∈ (extChartAt I c).target) :
    let T := AffineHaarWeakTransport.affine
      (coordinateFrame e) (-coordinateFrame e z)
    ∃ (U : Set CoordinatePlane) (w : CoordinatePlane → ℝ),
      IsOpen U ∧ T z ∈ U ∧ Continuous w ∧
      (∀ᵐ x ∂(volume : Measure CoordinatePlane),
        x ∈ U ∩ upperHalfPlane →
          w x = f ((extChartAt I c).symm (T.symm x))) ∧
      ∀ y, y 0 = 0 → w y = 0 := by
  dsimp only
  obtain ⟨radius, hradius, hH2, htrace⟩ := h.2.2.2 c z hz hzT
  exact FixedHessianZeroTraceContinuous.exists_local_continuous_zero_boundary
    hradius hH2 htrace

/-- For a genuine half-space model, the local continuous zero-trace
coordinate representative returns through the chart as a physical
Riemannian-area representative on an open boundary neighborhood. -/
theorem IsWeakZeroDirichletSolutionFor.exists_local_physical_continuous_zero_boundary
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    [RiemannianBundle (fun x : X ↦
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x)]
    [IsContMDiffRiemannianBundle ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x)]
    {load f : X → ℝ}
    {G : ∀ x : X,
      TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) x →L[ℝ] ℝ}
    (h : IsWeakZeroDirichletSolutionFor
      ((𝓡∂ 2).transContinuousLinearEquiv e) e load f G)
    (c : X) (z : EuclideanSpace ℝ (Fin 2))
    (hz : z ∈ frontier (range ((𝓡∂ 2).transContinuousLinearEquiv e)))
    (hzT : z ∈ (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).target) :
    ∃ (V : Set X) (g : X → ℝ),
      IsOpen V ∧
      (extChartAt ((𝓡∂ 2).transContinuousLinearEquiv e) c).symm z ∈ V ∧
      ContinuousOn g V ∧
      f =ᵐ[(Pointwise.riemannianMeasure
        ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)).restrict V] g ∧
      ∀ p ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X,
        p ∈ V → g p = 0 := by
  obtain ⟨radius, hradius, hH2, htrace⟩ := h.2.2.2 c z hz hzT
  exact
    RiemannianFixedHessianZeroTracePhysicalContinuous.exists_local_physical_continuous_zero_boundary
      e c z hz hzT hradius hH2 htrace

/-- The local physical representatives at boundary points glue with the
interior continuous representative into one global continuous version of the
weak zero-Dirichlet solution.  Its boundary values are literally zero. -/
theorem IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hI : (𝓡∂ 2).transContinuousLinearEquiv e = I)
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦
      TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    {load f : X → ℝ}
    {G : ∀ x : X,
      TangentSpace I x →L[ℝ] ℝ}
    (h : IsWeakZeroDirichletSolutionFor I e load f G) :
    ∃ F : X → ℝ, Continuous F ∧
      f =ᵐ[Pointwise.riemannianMeasure
        I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F ∧
      ∀ p ∈ I.boundary X, F p = 0 := by
  classical
  subst I
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := X) I b.addHaar b
  obtain ⟨fI, hfI, hIf⟩ := h.exists_continuous_interior I e
  have hlocal : ∀ p ∈ (Set.univ : Set X),
      ∃ S : Set X, IsOpen S ∧ p ∈ S ∧ S ⊆ Set.univ ∧
        ∃ r : X → ℝ, ContinuousOn r S ∧ f =ᵐ[dA.restrict S] r := by
    intro p _
    by_cases hpB : p ∈ I.boundary X
    · let z := extChartAt I p p
      have hpSource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
      have hzT : z ∈ (extChartAt I p).target :=
        (extChartAt I p).map_source hpSource
      have hpChartSource : p ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
        simpa only [extChartAt_source] using hpSource
      have hz : z ∈ frontier (range I) :=
        FullChartBoundaryTransition.coordinates_mem_model_boundary
          (c := p) (p := p) e hpChartSource hpB
      obtain ⟨S, r, hS, hpS, hr, hae, _hrzero⟩ :=
        h.exists_local_physical_continuous_zero_boundary e p z hz hzT
      refine ⟨S, hS, ?_, subset_univ S, r, hr, ?_⟩
      · change (extChartAt I p).symm z ∈ S at hpS
        simpa only [z, (extChartAt I p).left_inv hpSource] using hpS
      · exact hae
    · have hpI : p ∈ I.interior X := by
        rw [← I.compl_boundary]
        exact hpB
      exact ⟨I.interior X, I.isOpen_interior (n := ∞) (by simp), hpI,
        subset_univ _, fI, hfI, ae_restrict_of_ae hIf⟩
  obtain ⟨F, hF, hIfGlobal⟩ := PhysicalC1Patching.exists_global_continuous
    dA (U := (Set.univ : Set X)) (s := f) hlocal
  have hFcont : Continuous F := continuousOn_univ.mp hF
  have hIfGlobal' : f =ᵐ[dA] F := by
    simpa only [Measure.restrict_univ] using hIfGlobal
  refine ⟨F, hFcont, hIfGlobal', ?_⟩
  intro p hpB
  let z := extChartAt I p p
  have hpSource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hzT : z ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpSource
  have hpChartSource : p ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
    simpa only [extChartAt_source] using hpSource
  have hz : z ∈ frontier (range I) :=
    FullChartBoundaryTransition.coordinates_mem_model_boundary
      (c := p) (p := p) e hpChartSource hpB
  obtain ⟨S, r, hS, hpS, hr, hae, hrzero⟩ :=
    h.exists_local_physical_continuous_zero_boundary e p z hz hzT
  have hpS' : p ∈ S := by
    change (extChartAt I p).symm z ∈ S at hpS
    simpa only [z, (extChartAt I p).left_inv hpSource] using hpS
  have hrF : EqOn r F S :=
    dA.eqOn_open_of_ae_eq (hae.symm.trans (ae_restrict_of_ae hIfGlobal'))
      hS hr hFcont.continuousOn
  exact (hrF hpS').symm.trans (hrzero p hpB hpS')

/-- The global continuous zero-boundary representative specialized to the
literal standard half-space model used by the conformal compactification. -/
theorem IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary_refl
    [IsManifold (𝓡∂ 2) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace (𝓡∂ 2) x)]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ}
    (h : IsWeakZeroDirichletSolutionFor (𝓡∂ 2)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) load f G) :
    ∃ F : X → ℝ, Continuous F ∧
      f =ᵐ[Pointwise.riemannianMeasure (𝓡∂ 2)
        (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ
          (EuclideanSpace ℝ (Fin 2)))).addHaar
        (halfSpaceBasis (ContinuousLinearEquiv.refl ℝ
          (EuclideanSpace ℝ (Fin 2))))] F ∧
      ∀ p ∈ (𝓡∂ 2).boundary X, F p = 0 := by
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  exact h.exists_global_continuous_zero_boundary (𝓡∂ 2) e trans_refl_eq

/-- The globally continuous physical representative is canonically determined
by the retained Dirichlet-energy element.  In particular, two independently
chosen compatible carriers of the same energy element cannot lead to
different pointwise representatives. -/
theorem IsEnergyWeakZeroDirichletSolutionFor.continuous_representative_unique
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X] [CompactSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin 2)) (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load₁ load₂ f₁ f₂ : X → ℝ}
    {energy : DirichletEnergyCompletion.Space I
      (Pointwise.riemannianMeasure (M := X) I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e))}
    {G₁ G₂ : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (h₁ : IsEnergyWeakZeroDirichletSolutionFor I e load₁ energy f₁ G₁)
    (h₂ : IsEnergyWeakZeroDirichletSolutionFor I e load₂ energy f₂ G₂)
    {F₁ F₂ : X → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    (hae₁ : f₁ =ᵐ[Pointwise.riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F₁)
    (hae₂ : f₂ =ᵐ[Pointwise.riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F₂) :
    F₁ = F₂ := by
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  let K : {K : Set X // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨T₁, hT₁, hread₁, _hG₁, _he₁⟩ := h₁.2
  obtain ⟨T₂, hT₂, hread₂, _hG₂, _he₂⟩ := h₂.2
  have hT : T₁ K = T₂ K := by
    have hfun : (T₁ K : DirichletEnergyCompletion.Space I dA →
        Lp ℝ 2 (dA.restrict K.val)) = T₂ K := by
      apply (DirichletEnergyCompletion.dense_tests I dA).equalizer
        (T₁ K).continuous (T₂ K).continuous
      funext test
      exact (hT₁ K test).trans (hT₂ K test).symm
    exact ContinuousLinearMap.ext fun x ↦ congrFun hfun x
  have hff : f₁ =ᵐ[dA] f₂ := by
    have h₁' := (hread₁ K).1
    have h₂' := (hread₂ K).1
    rw [hT] at h₁'
    have hr := h₁'.trans h₂'.symm
    simpa only [K, Measure.restrict_univ] using hr
  letI : Measure.IsOpenPosMeasure dA :=
    SteklovLean.isOpenPosMeasure_riemannianMeasure_of_manifold
      (M := X) I b.addHaar b
  have hF : EqOn F₁ F₂ (Set.univ : Set X) :=
    dA.eqOn_open_of_ae_eq
      (ae_restrict_of_ae (hae₁.symm.trans (hff.trans hae₂)))
      isOpen_univ hF₁.continuousOn hF₂.continuousOn
  funext x
  exact hF (mem_univ x)

/-- The concrete weak Poisson package exposes one retained compatible carrier
together with the full sourced equation expected by the local regularity
bootstrap.  The missing right-hand integrability follows from the supplied
global `L²` load and the compact smooth test. -/
theorem IsWeakZeroDirichletSolutionFor.exists_compatible_equation_carrier
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (hload : MemLp load 2 (Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)))
    (h : IsWeakZeroDirichletSolutionFor I e load f G) :
    ∃ (D : CountableChartCover (M := X) I)
      (v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
        (fun _ : X ↦ (1 : ℝ)) 0
        (by simpa using
          (Module.finrank_eq_card_basis (halfSpaceBasis e))) (D.fullAtlas I)),
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).fn = f ∧
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).gradient = G ∧
      ∀ test : DirichletEnergySeminorm.Test I
          (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e)),
        Integrable (fun p ↦
          (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e) v.1).gradient p
            (ContGrad.grad I (DirichletEnergySeminorm.fn I
              (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
                (halfSpaceBasis e)) test) p))
          (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e)) ∧
        Integrable (fun p ↦ load p * DirichletEnergySeminorm.fn I
          (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e)) test p)
          (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e)) ∧
        (∫ p, (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e) v.1).gradient p
              (ContGrad.grad I (DirichletEnergySeminorm.fn I
                (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
                  (halfSpaceBasis e)) test) p)
            ∂(Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e))) =
          ∫ p, load p * DirichletEnergySeminorm.fn I
            (Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e)) test p
            ∂(Pointwise.riemannianMeasure I (halfSpaceBasis e).addHaar
              (halfSpaceBasis e)) := by
  let b := halfSpaceBasis e
  let dA := Pointwise.riemannianMeasure (M := X) I b.addHaar b
  obtain ⟨D, v, hvf, hvG⟩ := h.2.1
  refine ⟨D, v, hvf, hvG, fun test ↦ ?_⟩
  have hbase := h.2.2.1 test
  have htest : MemLp (DirichletEnergySeminorm.fn I dA test) 2 dA :=
    (DirichletEnergySeminorm.regular I dA test).continuous.memLp_of_hasCompactSupport
      (DirichletEnergySeminorm.compact I dA test)
  refine ⟨?_, MemLp.integrable_mul (p := 2) (q := 2) hload htest, ?_⟩
  · simpa only [b, dA, hvG] using hbase.1
  · simpa only [b, dA, hvG] using hbase.2

/-- The retained compatible carrier of a compact weak Poisson solution has
intrinsic weak Hessian trace equal almost everywhere to the negative load in
every interior chart.  Global `L²` control of the load supplies both the test
pairing integrability and the chart-local source integrability. -/
theorem IsWeakZeroDirichletSolutionFor.exists_compatible_trace_eq_neg_load_ae
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [CompactSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (hload : MemLp load 2 (Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)))
    (h : IsWeakZeroDirichletSolutionFor I e load f G) :
    ∃ (D : CountableChartCover (M := X) I)
      (v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
        (fun _ : X ↦ (1 : ℝ)) 0
        (by simpa using
          (Module.finrank_eq_card_basis (halfSpaceBasis e))) (D.fullAtlas I)),
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).fn = f ∧
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).gradient = G ∧
      ∀ c : X, ∀ᵐ z ∂(halfSpaceBasis e).addHaar,
        z ∈ ClosableManifold.chartU I c →
        IntrinsicHessianTrace.weakIntrinsicHessianTrace I (D.fullAtlas I)
          (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e) v.1) ((extChartAt I c).symm z) =
          -load ((extChartAt I c).symm z) := by
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    halfSpaceBasis e
  let dA : Measure X :=
    Pointwise.riemannianMeasure (M := X) I b.addHaar b
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simpa [b] using (Module.finrank_eq_card_basis b)
  obtain ⟨D, v, hvf, hvG⟩ := h.2.1
  refine ⟨D, v, hvf, hvG, fun c ↦ ?_⟩
  have Hweak (test : DirichletEnergySeminorm.Test I dA) :
      Integrable (fun p ↦
        (InvariantWeakW22T.raw I b.addHaar b v.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I dA test) p)) dA ∧
      Integrable (fun p ↦ load p *
        DirichletEnergySeminorm.fn I dA test p) dA ∧
      (∫ p, (InvariantWeakW22T.raw I b.addHaar b v.1).gradient p
          (ContGrad.grad I (DirichletEnergySeminorm.fn I dA test) p) ∂dA) =
        ∫ p, load p * DirichletEnergySeminorm.fn I dA test p ∂dA := by
    have hbase := h.2.2.1 test
    have htest : MemLp (DirichletEnergySeminorm.fn I dA test) 2 dA :=
      (DirichletEnergySeminorm.regular I dA test).continuous.memLp_of_hasCompactSupport
        (DirichletEnergySeminorm.compact I dA test)
    refine ⟨?_, MemLp.integrable_mul (p := 2) (q := 2) hload htest, ?_⟩
    · simpa only [b, dA, hvG] using hbase.1
    · simpa only [b, dA, hvG] using hbase.2
  apply RiemannianCompatibleWeakFlux.weakTrace_eq_neg_physicalLoad_ae_of_memLp
    I b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0 hE D c v measurable_const
      (fun _ ↦ zero_lt_one) load
  · simpa only [dA, Measure.restrict_univ] using hload
  · exact Hweak

/-- A single retained carrier simultaneously supplies the global continuous
interior representative and the exact almost-everywhere Poisson trace
equation.  This is the concrete input for the remaining variable-coefficient
smooth bootstrap. -/
theorem IsWeakZeroDirichletSolutionFor.exists_continuous_trace_solution
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [IsManifold I ∞ X]
    [CompactSpace X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I x)]
    [IsFiniteMeasureOnCompacts (Pointwise.riemannianMeasure (M := X) I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e))]
    {load f : X → ℝ}
    {G : ∀ x : X, TangentSpace I x →L[ℝ] ℝ}
    (hload : MemLp load 2 (Pointwise.riemannianMeasure I
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)))
    (h : IsWeakZeroDirichletSolutionFor I e load f G) :
    ∃ (D : CountableChartCover (M := X) I)
      (v : RiemannianCompatibleWeakW22.CompatibleWeakW22 I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
        (fun _ : X ↦ (1 : ℝ)) 0
        (by simpa using
          (Module.finrank_eq_card_basis (halfSpaceBasis e))) (D.fullAtlas I))
      (r : X → ℝ),
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).fn = f ∧
      (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
        (halfSpaceBasis e) v.1).gradient = G ∧
      ContinuousOn r (I.interior X) ∧
      f =ᵐ[Pointwise.riemannianMeasure I
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] r ∧
      ∀ c : X, ∀ᵐ z ∂(halfSpaceBasis e).addHaar,
        z ∈ ClosableManifold.chartU I c →
        IntrinsicHessianTrace.weakIntrinsicHessianTrace I (D.fullAtlas I)
          (InvariantWeakW22T.raw I (halfSpaceBasis e).addHaar
            (halfSpaceBasis e) v.1) ((extChartAt I c).symm z) =
          -load ((extChartAt I c).symm z) := by
  let b := halfSpaceBasis e
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    simpa using (Module.finrank_eq_card_basis b)
  obtain ⟨D, v, hvf, hvG, htrace⟩ :=
    h.exists_compatible_trace_eq_neg_load_ae I e hload
  obtain ⟨r, hr, her⟩ :=
    RiemannianCompatibleLocalContinuous.exists_global_continuous_interior
      I b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0 hE D continuous_const
        (fun _ ↦ zero_lt_one) v
  refine ⟨D, v, r, hvf, hvG, hr, ?_, htrace⟩
  have hmeasure : MS.mu0 I b.addHaar b (fun _ : X ↦ (1 : ℝ)) 0 =
      Pointwise.riemannianMeasure I b.addHaar b := by
    change (Pointwise.riemannianMeasure I b.addHaar b).withDensity
      (Pointwise.wt (fun _ : X ↦ (1 : ℝ)) (2 * 0)) = _
    rw [Pointwise.wt_one]
    exact withDensity_one
  rw [hmeasure] at her
  exact Filter.EventuallyEq.of_eq hvf.symm |>.trans her

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Every coefficient vector has an actual compactified weak correction for
the negative Laplacian of its cutoff principal part.  The sign convention is
the energy convention `∫⟨∇f,∇φ⟩ = ∫ load*φ`, hence `Δf = -load`; adding `f`
to the cutoff principal family is the desired harmonic cancellation. -/
theorem exists_weak_zeroDirichlet_correction
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
      halfSpaceFillingIsManifold_of_smoothPunctureCharts
        p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
    let ghat1 := metricAtOne ghat
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) ∞
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.inner, ghat1.contMDiff, fun _ _ _ ↦ rfl⟩
    ∃ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ x : Filling (M := M) (J := J),
        TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
        (filledCutoffLoad g order p μ data coeff) f G := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  letI : IsManifold (𝓡∂ 2) ∞ (Filling (M := M) (J := J)) :=
    halfSpaceFillingIsManifold_of_smoothPunctureCharts
      p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let e := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  generalize hIdef : (𝓡∂ 2).transContinuousLinearEquiv e = I'
  have hI : I' = (𝓡∂ 2) := hIdef.symm.trans trans_refl_eq
  letI : IsManifold I' ∞ (Filling (M := M) (J := J)) :=
    hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞
      (Filling (M := M) (J := J)))
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ghat' : ContMDiffRiemannianMetric I' 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) := by
    cases hI.symm
    exact metricAtOne ghat
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
    ⟨ghat'.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
    ⟨ghat'.inner, ghat'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I' ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) := by
    cases hI
    exact ⟨ghat.inner, ghat.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I' 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
    ⟨ghat'.inner, ghat'.contMDiff, fun _ _ _ ↦ rfl⟩
  let ghatTrans : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x) := by
    cases hIdef
    exact ghat'
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatTrans.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatTrans.inner, ghatTrans.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatTrans.inner, ghatTrans.contMDiff, fun _ _ _ ↦ rfl⟩
  let b := halfSpaceBasis e
  let dA : Measure (Filling (M := M) (J := J)) :=
    Pointwise.riemannianMeasure (M := Filling (M := M) (J := J))
      I b.addHaar b
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := Filling (M := M) (J := J)) I b.addHaar b
  let Aatlas : CountableChartCover
      (M := Filling (M := M) (J := J)) I :=
    Classical.choice (exists_countableChartCover
      (M := Filling (M := M) (J := J)) I)
  let D : CountableChartCover
      (M := Filling (M := M) (J := J)) I :=
    Classical.choice (exists_countableChartCover
      (M := Filling (M := M) (J := J)) I)
  have hb : IsCompact (I.boundary (Filling (M := M) (J := J))) :=
    isCompact_univ.of_isClosed_subset
      (I.isClosed_boundary (n := ∞) (by simp)) (subset_univ _)
  have hcomponents : ∀ x : Filling (M := M) (J := J),
      ∃ q ∈ connectedComponent x,
        q ∈ I.boundary (Filling (M := M) (J := J)) := by
    have hcomponents' : ∀ x : Filling (M := M) (J := J),
        ∃ q ∈ connectedComponent x,
          q ∈ I'.boundary (Filling (M := M) (J := J)) := by
      cases hI
      exact geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent
    cases hIdef
    exact hcomponents'
  have hload : MemLp (filledCutoffLoad g order p μ data coeff) 2 dA := by
    apply (contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
      hμ data coeff).continuous.memLp_of_hasCompactSupport
    exact HasCompactSupport.intro isCompact_univ (by simp)
  have hloadRestrict : MemLp (filledCutoffLoad g order p μ data coeff) 2
      (dA.restrict (Set.univ : Set (Filling (M := M) (J := J)))) := by
    simpa only [Measure.restrict_univ] using hload
  obtain ⟨f, G, Hess, C, u, hcarrier, hrest⟩ :=
    RiemannianEnergyCompactCompatiblePoisson.exists_compatible
      e ghatTrans Aatlas D hb hcomponents
      ⟨Set.univ, isCompact_univ⟩
      (filledCutoffLoad g order p μ data coeff) hloadRestrict inferInstance
  obtain ⟨v, hfn, hgrad, hhess, hweak, hpde, hboundary⟩ := hrest
  have hsol : IsWeakZeroDirichletSolutionFor I e
      (filledCutoffLoad g order p μ data coeff) f G := by
    refine ⟨hweak, ⟨D, v, hfn, hgrad⟩, ?_, hboundary⟩
    intro test
    obtain ⟨hint, heq⟩ := hpde test
    exact ⟨hint, by simpa only [Measure.restrict_univ] using heq⟩
  have hsol' : ∃ (f : Filling (M := M) (J := J) → ℝ)
      (G : ∀ x : Filling (M := M) (J := J), TangentSpace I' x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I' e
        (filledCutoffLoad g order p μ data coeff) f G := by
    cases hIdef
    exact ⟨f, G, hsol⟩
  cases hI
  exact hsol'

end SteklovLean.ConformalCutoffPrincipalPoisson

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_continuous_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_continuous_interior

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_local_continuous_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_local_continuous_zero_boundary

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_local_physical_continuous_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_local_physical_continuous_zero_boundary

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_global_continuous_zero_boundary_refl

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsEnergyWeakZeroDirichletSolutionFor.continuous_representative_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsEnergyWeakZeroDirichletSolutionFor.continuous_representative_unique

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_compatible_equation_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_compatible_equation_carrier

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_compatible_trace_eq_neg_load_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_compatible_trace_eq_neg_load_ae

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_continuous_trace_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.IsWeakZeroDirichletSolutionFor.exists_continuous_trace_solution

/-- info: 'SteklovLean.ConformalCutoffPrincipalPoisson.exists_weak_zeroDirichlet_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalPoisson.exists_weak_zeroDirichlet_correction

end AxiomCheck
