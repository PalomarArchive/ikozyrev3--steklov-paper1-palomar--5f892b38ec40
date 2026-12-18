module

public import SteklovLean.ConformalCutoffPrincipalPoisson

@[expose] public section

/-!
# Linear compact Poisson energy families with physical representatives

This module combines the common continuous linear energy solver with compatible
physical weak-W²,² representatives before any later geometric model transport.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 15000000

open Bundle Filter InnerProductSpace Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ConformalCutoffPrincipalEnergyFamily

open BoundaryInteriorAtlas
open ConformalCutoffPrincipalPoisson
open FullChartAffineWeakJet
open GenuineWeakW22 InvariantWeakW22

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X] [Nonempty X]
  [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Combine the common linear energy solver with compatible physical
representatives before any geometric model transport is performed.  Keeping
this construction opaque prevents later equality transport from unfolding the
entire Poisson carrier proof. -/
theorem exists_energy_compatible_family
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold ((𝓡∂ 2).transContinuousLinearEquiv e) ∞ X]
    (g : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x))
    (Aatlas D : CountableChartCover
      (M := X) ((𝓡∂ 2).transContinuousLinearEquiv e))
    (hb : IsCompact (((𝓡∂ 2).transContinuousLinearEquiv e).boundary X))
    (hcomponents : ∀ x : X, ∃ q ∈ connectedComponent x,
      q ∈ ((𝓡∂ 2).transContinuousLinearEquiv e).boundary X) :
    letI : RiemannianBundle (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle
        ((𝓡∂ 2).transContinuousLinearEquiv e) 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace
          ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
      ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
    let dA := Pointwise.riemannianMeasure
      ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := X) ((𝓡∂ 2).transContinuousLinearEquiv e)
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)
    ∀ (loads : V →ₗ[ℝ] (X → ℝ)),
      (∀ c, MemLp (loads c) 2 (dA.restrict Set.univ)) →
      ∃ W : V →L[ℝ] DirichletEnergyCompletion.Space
          ((𝓡∂ 2).transContinuousLinearEquiv e) dA,
        (∀ (c : V) (test : DirichletEnergySeminorm.Test
            ((𝓡∂ 2).transContinuousLinearEquiv e) dA),
          inner ℝ (W c) (test : DirichletEnergyCompletion.Space
            ((𝓡∂ 2).transContinuousLinearEquiv e) dA) =
            ∫ x in Set.univ, loads c x *
              DirichletEnergySeminorm.fn
                ((𝓡∂ 2).transContinuousLinearEquiv e) dA test x ∂dA) ∧
        ∀ c : V, ∃ (f : X → ℝ)
          (G : ∀ x : X, TangentSpace
            ((𝓡∂ 2).transContinuousLinearEquiv e) x →L[ℝ] ℝ),
          IsEnergyWeakZeroDirichletSolutionFor
            ((𝓡∂ 2).transContinuousLinearEquiv e) e
            (loads c) (W c) f G := by
  intro dA loads hloads
  letI : RiemannianBundle (fun x : X ↦ TangentSpace
      ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
    ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace
        ((𝓡∂ 2).transContinuousLinearEquiv e) x) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ ↦ rfl⟩
  letI : IsFiniteMeasureOnCompacts dA :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := X) ((𝓡∂ 2).transContinuousLinearEquiv e)
      (halfSpaceBasis e).addHaar (halfSpaceBasis e)
  obtain ⟨W, _hWnorm, hW⟩ :=
    RiemannianEnergyCompactCompatiblePoisson.exists_energy_solution_family
      e g Aatlas hb hcomponents loads hloads
  refine ⟨W, hW, ?_⟩
  intro c
  let Kload : {K : Set X // IsCompact K} := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨T, w, f, G, Hess, C, u, hT, hlocal, henergy,
    hG, henergyGradient, hcarrier, v, hfn, hgrad, hhess, hweak, hpde,
    hboundary⟩ :=
    RiemannianEnergyCompactCompatiblePoisson.exists_compatible_of_pairing
      e g Aatlas D hb hcomponents Kload (loads c)
      (by simpa only [Kload] using hloads c) (W c)
      (by simpa only [Kload] using hW c) inferInstance
  have hsol : IsWeakZeroDirichletSolutionFor
      ((𝓡∂ 2).transContinuousLinearEquiv e) e (loads c) f G := by
    refine ⟨hweak, ⟨D, v, hfn, hgrad⟩, ?_, hboundary⟩
    intro test
    obtain ⟨hint, heq⟩ := hpde test
    exact ⟨hint, by simpa only [Kload, Measure.restrict_univ] using heq⟩
  refine ⟨f, G, hsol, T, hT, ?_, hG, henergyGradient⟩
  intro K
  rw [henergy]
  exact hlocal K


end SteklovLean.ConformalCutoffPrincipalEnergyFamily
