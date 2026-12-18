module

public import SteklovLean.ConformalPrescribedSobolevPresentation
public import SteklovLean.FinitePunctureBoundaryPartitionLift

@[expose] public section

/-! # Matched original and filled physical Sobolev presentations

Both localization operators are constructed from genuine geometry at one
common scale. The original surface chooses the finite patches; filling lifts
those exact patches and partition weights. No analytic matching is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Bundle Manifold Set MeasureTheory
open scoped ContDiff Manifold Topology
namespace SteklovLean.FinitePunctureSobolevPresentations
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureStandingGeometry
open FinitePunctureChartedSpace FinitePunctureHalfSpaceCharts FinitePunctureSmoothTransitions
open FinitePunctureOldChartGeometry FinitePunctureSmoothZeroExtension
open ConformalDirichletModelTransport ConformalBoundaryChartMeasure
open ConformalBoundarySobolevPresentation
abbrev Model2 := EuclideanSpace ℝ (Fin 2)
variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]
  (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ) (geom : StandingEndGeometry p R)
  (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞ (p l) (p l).source)
  (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞ (p l).symm (p l).target)
  (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2 (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
  (hb : IsCompact ((𝓡∂ 2).boundary M))

/-- Construct matching presentations on the actual two surfaces. The metric
on each surface supplies its own canonical length measure. Compatibility of
these measures and the physical isometry is proved in the metric filling
adapter, independently of this coordinate construction. -/
theorem exists_matched :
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
  ∀ ghat : ContMDiffRiemannianMetric (𝓡∂ 2) 1 Model2
      (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q),
    ∀ hhatb : IsCompact ((𝓡∂ 2).boundary (Filling (M := M) (J := J))),
    ∃ A : Presentation (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm
        (ConformalBoundaryMeasure.measure g hb),
    ∃ B : Presentation (𝓡∂ 2) (ContinuousLinearEquiv.refl ℝ Model2) trans_refl_eq.symm
        (ConformalBoundaryMeasure.measure ghat hhatb),
    ∃ index : Fin A.size ≃ Fin B.size,
      (∀ i θ, B.point (index i) θ = ofOriginal (A.point i θ)) ∧
      (∀ i θ, A.weight i θ = B.weight (index i) θ) := by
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
  intro ghat hhatb
  let e := ContinuousLinearEquiv.refl ℝ Model2
  obtain ⟨C⟩ := BoundaryInteriorAtlas.exists_countableChartCover (M := M) (𝓡∂ 2)
  obtain ⟨r, P, hcover, ⟨W⟩⟩ := FullChartBoundaryPartition.exists_finite_partition (𝓡∂ 2) C hb
  obtain ⟨D, index, Q, V, hindex, _, hmatch⟩ :=
    FinitePunctureBoundaryPartitionLift.exists_finite_system p R geom hp hpInv C P W hcover
  obtain ⟨a, ha, hA⟩ := ConformalPrescribedSobolevPresentation.exists_large_scale
    (𝓡∂ 2) e trans_refl_eq.symm g hb C P W
  obtain ⟨b, hbpos, hB⟩ := ConformalPrescribedSobolevPresentation.exists_large_scale
    (𝓡∂ 2) e trans_refl_eq.symm ghat hhatb D Q V
  let scale := max a b + 1
  obtain ⟨A, iA, hAp, hAw⟩ := hA scale (by dsimp [scale]; linarith [le_max_left a b])
  obtain ⟨B, iB, hBp, hBw⟩ := hB scale (by dsimp [scale]; linarith [le_max_right a b])
  have hcentre (i : Fin r) : D.centres (Q i).chartIndex = ofOriginal (C.centres (P i).chartIndex) := by
    rw [(hmatch i).1, hindex]
  have hmodel (i : Fin r) : (Q i).modelPoint = (P i).modelPoint := (hmatch i).2.1
  have hweights (i : Fin r) : (V.weights i : Filling (M := M) (J := J) → ℝ) =
      zeroExtension (W.weights i) := (hmatch i).2.2.2.2.2.2
  have hpoint (z : Model2) (c : M) (t : ℝ) :
      point (𝓡∂ 2) e z (ofOriginal c : Filling (M := M) (J := J)) t =
        ofOriginal (point (𝓡∂ 2) e z c t) := by
    simp only [point, extChartAt_coe_symm, fillingChartedSpace_chartAt_ofOriginal]
    rfl
  have hparameters (z : Model2) (c : M) :
      parameters (𝓡∂ 2) e z (ofOriginal c : Filling (M := M) (J := J)) =
        parameters (𝓡∂ 2) e z c := by
    unfold parameters
    rw [extChartAt_target_ofOriginal p R geom.radius_pos geom.target_eq geom.source_disjoint]
  refine ⟨A, B, iA.symm.trans iB, ?_, ?_⟩
  · intro i θ
    obtain ⟨j, rfl⟩ := iA.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hBp, hAp, hcentre, hmodel, hpoint]
  · intro i θ
    obtain ⟨j, rfl⟩ := iA.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hBw, hAw, hcentre, hmodel,
      hparameters, hweights]
    congr 1

end SteklovLean.FinitePunctureSobolevPresentations

/-- info: 'SteklovLean.FinitePunctureSobolevPresentations.exists_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureSobolevPresentations.exists_matched
