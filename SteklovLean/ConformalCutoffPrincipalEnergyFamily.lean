module

public import SteklovLean.RiemannianEnergyCompatibleFamily
public import SteklovLean.ConformalContinuousEnergyFamily

@[expose] public section

/-!
# The linear energy family of conformal principal corrections

The literal filled cutoff loads are fed simultaneously into the compact
Dirichlet energy solver.  Every value of the resulting continuous linear map
is then attached, by energy uniqueness, to a compatible physical weak-W²,²
representative with zero boundary trace.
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
open ConformalCutoffPrincipalLoad
open ConformalCutoffPrincipalPoisson
open ConformalGlobalAdmissibleSpace
open ConformalPaperF1
open ConformalVariableOrderAsymptoticData
open FinitePunctureConformalMetricOverlap
open FinitePunctureConformalHarmonicity
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing
open FullChartAffineWeakJet
open HigherOrderPuncturePrincipalParts
open GenuineWeakW22 InvariantWeakW22

theorem trans_refl_eq :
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

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- All cutoff principal loads have one continuous linear family of energy
corrections.  For every coefficient vector, the corresponding energy value
has an actual compatible physical weak-W²,² representative with the exact
sourced equation and zero first trace. -/
theorem exists_native_energy_weak_zeroDirichlet_correction_family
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
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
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
    let I := (𝓡∂ 2).transContinuousLinearEquiv e
    letI : IsManifold I ∞ (Filling (M := M) (J := J)) := by
      dsimp only [I]
      rw [trans_refl_eq]
      infer_instance
    let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
    let ghatI : ContMDiffRiemannianMetric I 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) := by
      dsimp only [I]
      rw [trans_refl_eq]
      exact metricAtOne ghat
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
      ⟨ghatI.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
      ⟨ghatI.inner, ghatI.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle I 1
        (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
      ⟨ghatI.inner, ghatI.contMDiff, fun _ _ _ ↦ rfl⟩
    let b := halfSpaceBasis e
    let dA := Pointwise.riemannianMeasure I b.addHaar b
    letI : IsFiniteMeasureOnCompacts dA :=
      isFiniteMeasureOnCompacts_riemannianMeasure
        (M := Filling (M := M) (J := J)) I b.addHaar b
    ∃ W : Coefficients J order →L[ℝ]
        DirichletEnergyCompletion.Space I dA,
      (∀ (c : Coefficients J order)
        (test : DirichletEnergySeminorm.Test I dA),
        inner ℝ (W c)
          (test : DirichletEnergyCompletion.Space I dA) =
            ∫ x, filledCutoffLoad g order p μ data c x *
              DirichletEnergySeminorm.fn I dA test x ∂dA) ∧
      (∀ c : Coefficients J order,
        ∃ (f : Filling (M := M) (J := J) → ℝ)
          (G : ∀ x : Filling (M := M) (J := J),
            TangentSpace I x →L[ℝ] ℝ),
          IsEnergyWeakZeroDirichletSolutionFor I e
            (filledCutoffLoad g order p μ data c) (W c) f G) ∧
      ∃ F : Coefficients J order →ₗ[ℝ]
          (Filling (M := M) (J := J) → ℝ),
        ∀ c : Coefficients J order,
          Continuous (F c) ∧
          (∀ x ∈ I.boundary (Filling (M := M) (J := J)), F c x = 0) ∧
          ∃ (f : Filling (M := M) (J := J) → ℝ)
            (G : ∀ x : Filling (M := M) (J := J),
              TangentSpace I x →L[ℝ] ℝ),
            IsEnergyWeakZeroDirichletSolutionFor I e
              (filledCutoffLoad g order p μ data c) (W c) f G ∧
            f =ᵐ[dA] F c := by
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
  let I := (𝓡∂ 2).transContinuousLinearEquiv e
  letI : IsManifold I ∞ (Filling (M := M) (J := J)) := by
    dsimp only [I]
    rw [trans_refl_eq]
    infer_instance
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ghatI : ContMDiffRiemannianMetric I 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) := by
    dsimp only [I]
    rw [trans_refl_eq]
    exact metricAtOne ghat
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatI.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatI.inner, ghatI.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle I 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I x) :=
    ⟨ghatI.inner, ghatI.contMDiff, fun _ _ _ ↦ rfl⟩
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
    dsimp only [I]
    rw [trans_refl_eq]
    exact geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent
  let loads := filledCutoffLoadLinear order p geom
    (fun l ↦ (hp l).of_le (by simp)) g μ data
  have hloads : ∀ c, MemLp (loads c) 2 (dA.restrict Set.univ) := by
    intro c
    have hload : MemLp (filledCutoffLoad g order p μ data c) 2 dA := by
      apply (contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
        hμ data c).continuous.memLp_of_hasCompactSupport
      exact HasCompactSupport.intro isCompact_univ (by simp)
    change MemLp (filledCutoffLoad g order p μ data c) 2
      (dA.restrict Set.univ)
    simpa only [Measure.restrict_univ] using hload
  obtain ⟨W, hW, hfamilyRaw⟩ :=
    exists_energy_compatible_family e ghatI Aatlas D hb hcomponents loads hloads
  have hfamily : ∀ c : Coefficients J order,
      ∃ (f : Filling (M := M) (J := J) → ℝ)
        (G : ∀ x : Filling (M := M) (J := J),
          TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) x →L[ℝ] ℝ),
        IsEnergyWeakZeroDirichletSolutionFor
          ((𝓡∂ 2).transContinuousLinearEquiv e) e
          (filledCutoffLoad g order p μ data c) (W c) f G := by
    intro c
    have hc := hfamilyRaw c
    change ∃ (f : Filling (M := M) (J := J) → ℝ)
        (G : ∀ x : Filling (M := M) (J := J),
          TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) x →L[ℝ] ℝ),
      IsEnergyWeakZeroDirichletSolutionFor
        ((𝓡∂ 2).transContinuousLinearEquiv e) e
        (filledCutoffLoad g order p μ data c) (W c) f G at hc
    exact hc
  obtain ⟨Flinear, hFlinear⟩ :=
    ConformalContinuousEnergyFamily.exists_linear_continuous_zero_boundary_representatives
      I e rfl loads W hfamily
  refine ⟨W, ?_, hfamily, Flinear, hFlinear⟩
  intro c test
  have h := hW c test
  change _ = ∫ x in Set.univ,
    filledCutoffLoad g order p μ data c x *
      DirichletEnergySeminorm.fn I dA test x ∂dA at h
  simpa only [Measure.restrict_univ] using h

end SteklovLean.ConformalCutoffPrincipalEnergyFamily

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalEnergyFamily.exists_native_energy_weak_zeroDirichlet_correction_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalEnergyFamily.exists_native_energy_weak_zeroDirichlet_correction_family

end AxiomCheck
