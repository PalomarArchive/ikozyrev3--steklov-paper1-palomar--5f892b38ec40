module

public import SteklovLean.ConformalCutoffPrincipalPoisson

@[expose] public section

/-!
# Transporting a retained conformal Poisson carrier to the standard model

The compact energy API uses a model propositionally equal to the literal
half-space model of the article.  By making that model and its equality an
explicit parameter, equality elimination happens before the dependent weak
carrier is introduced.  This transports the gradient, weak equation, and
almost-everywhere representative together.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Manifold Topology

namespace SteklovLean.ConformalCutoffPrincipalModelTransport

open ConformalCutoffPrincipalLoad
open ConformalCutoffPrincipalPoisson
open ConformalPaperF1
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing
open FullChartAffineWeakJet

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Transport a weak solution and its chosen representative across an equality
of corner models.  The compact metric is explicit, so specializing this lemma
does not unfold the geometric compactification data. -/
theorem transport_to_standard_with_ae_of_metric
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X]
    (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2)) (hI : I' = (𝓡∂ 2))
    (ghat0 : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace (𝓡∂ 2) x))
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (load f F : X → ℝ) :
    letI : IsManifold I' ∞ X :=
      hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞ X)
    let ghat' : ContMDiffRiemannianMetric I' 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace I' x) := by
      cases hI
      exact ghat0
    letI : RiemannianBundle (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I' 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ x : X, TangentSpace I' x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I' e load f G →
      f =ᵐ[Pointwise.riemannianMeasure (M := X) I'
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F →
      ∃ G₀ : ∀ x : X, TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ,
        letI : RiemannianBundle
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle
            (EuclideanSpace ℝ (Fin 2))
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
            (EuclideanSpace ℝ (Fin 2))
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff, fun _ _ _ ↦ rfl⟩
        IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e load f G₀ ∧
        f =ᵐ[Pointwise.riemannianMeasure (M := X) (𝓡∂ 2)
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F := by
  subst I'
  dsimp only
  intro G hsol hfF
  exact ⟨G, hsol, hfF⟩

/-- Variant in which the metric on the source model is already available.
This avoids comparing two separately elaborated compactified metrics when the
weak carrier comes from an opaque energy-family theorem. -/
theorem transport_to_standard_with_ae_from_metric
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 2) X]
    (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2)) (hI : I' = (𝓡∂ 2))
    [IsManifold I' ∞ X]
    [IsManifold (𝓡∂ 2) ∞ X]
    (ghat' : ContMDiffRiemannianMetric I' 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace I' x))
    (ghat0 : ContMDiffRiemannianMetric (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : X ↦ TangentSpace (𝓡∂ 2) x))
    (hghat : HEq ghat' ghat0)
    (e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (load f F : X → ℝ) :
    letI : RiemannianBundle (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I' 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : X ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (G : ∀ x : X, TangentSpace I' x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I' e load f G →
      f =ᵐ[Pointwise.riemannianMeasure (M := X) I'
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F →
      ∃ G₀ : ∀ x : X, TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ,
        letI : RiemannianBundle
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle
            (EuclideanSpace ℝ (Fin 2))
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
            (EuclideanSpace ℝ (Fin 2))
            (fun x : X ↦ TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff, fun _ _ _ ↦ rfl⟩
        IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e load f G₀ ∧
        f =ᵐ[Pointwise.riemannianMeasure (M := X) (𝓡∂ 2)
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F := by
  subst I'
  cases hghat
  intro G hsol hfF
  exact ⟨G, hsol, hfF⟩


/-- A retained weak correction for a model equal to `𝓡∂ 2` is the same
physical scalar in the literal standard model.  Its supplied representative
is transported almost everywhere for the corresponding literal Riemannian
measure as well. -/
theorem transport_to_standard_with_ae
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (R r ρ : J → ℝ) (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (coeff : Coefficients J order)
    (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2)) (hI : I' = (𝓡∂ 2)) :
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
    let ghat0 := metricAtOne ghat
    letI : IsManifold I' ∞ (Filling (M := M) (J := J)) :=
      hI.symm ▸ (inferInstance : IsManifold (𝓡∂ 2) ∞
        (Filling (M := M) (J := J)))
    let ghat' : ContMDiffRiemannianMetric I' 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) := by
      cases hI
      exact ghat0
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
      ⟨ghat'.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I' 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) :=
      ⟨ghat'.inner, ghat'.contMDiff, fun _ _ _ ↦ rfl⟩
    ∀ (f F : Filling (M := M) (J := J) → ℝ)
      (G : ∀ x : Filling (M := M) (J := J),
        TangentSpace I' x →L[ℝ] ℝ),
      IsWeakZeroDirichletSolutionFor I' e
        (filledCutoffLoad g order p μ data coeff) f G →
      f =ᵐ[Pointwise.riemannianMeasure
        (M := Filling (M := M) (J := J)) I'
        (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F →
      ∃ G₀ : ∀ x : Filling (M := M) (J := J),
          TangentSpace (𝓡∂ 2) x →L[ℝ] ℝ,
        letI : RiemannianBundle
            (fun x : Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle
            (EuclideanSpace ℝ (Fin 2))
            (fun x : Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
            (EuclideanSpace ℝ (Fin 2))
            (fun x : Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) x) :=
          ⟨ghat0.inner, ghat0.contMDiff, fun _ _ _ ↦ rfl⟩
        IsWeakZeroDirichletSolutionFor (𝓡∂ 2) e
          (filledCutoffLoad g order p μ data coeff) f G₀ ∧
        f =ᵐ[Pointwise.riemannianMeasure
          (M := Filling (M := M) (J := J)) (𝓡∂ 2)
          (halfSpaceBasis e).addHaar (halfSpaceBasis e)] F := by
  subst I'
  dsimp only
  intro f F G hsol hfF
  exact ⟨G, hsol, hfF⟩

end SteklovLean.ConformalCutoffPrincipalModelTransport

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae_of_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae_of_metric

/-- info: 'SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae_from_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae_from_metric

/-- info: 'SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalModelTransport.transport_to_standard_with_ae

end AxiomCheck
