module

public import SteklovLean.ConformalPunctureReadingHarmonicity
public import SteklovLean.ConformalGlobalCorrectedModes
public import SteklovLean.ExplicitMetricFiniteGreen

@[expose] public section

/-!
# Zero-coefficient uniqueness in the literal conformal kernel

An element of the paper's literal zero-boundary kernel with vanishing
principal coefficient vector extends smoothly across every puncture. Its
extension is harmonic on the interior for the actual compactified metric.
The interior-only compact Green theorem then forces the extension, and hence
the original kernel element, to vanish.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

open Bundle InnerProductSpace Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace SteklovLean.ConformalLiteralKernelUniqueness

open BoundaryInteriorAtlas
open ConformalGlobalAdmissibleSpace
open ConformalGlobalCorrectedModes
open ConformalPaperF1
open ConformalPunctureReadingHarmonicity
open ConformalSmoothHarmonicSpace
open ExplicitMetricFiniteGreen
open FinitePunctureBoundary
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureTopology
open FinitePunctureValueGluing
open RiemannianCoordinateLaplacian

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J] [Nonempty J]

private theorem trans_refl_eq
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanHalfSpace 2)) :
    I.transContinuousLinearEquiv
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) = I := by
  apply ModelWithCorners.ext
  · funext x
    rfl
  · funext x
    rfl
  · rw [ModelWithCorners.source_eq, ModelWithCorners.source_eq]
  · rw [ModelWithCorners.target_eq, ModelWithCorners.target_eq,
      ModelWithCorners.transContinuousLinearEquiv_range]
    simp

/-- Vanishing canonical principal coefficients imply that a literal
zero-boundary harmonic field is zero. -/
theorem eq_zero_of_kernelCoefficient_eq_zero
    [Nonempty M]
    (order : J → ℕ) (R r rho : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g))
    (hcoeff : kernelCoefficientMap order R geom.radius_pos p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2)) u = 0) :
    u = 0 := by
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
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  obtain ⟨_bound, v, w, _hbound, _hv, _hinj, hwSmooth, hw, hwHarm, _hwuniq⟩ :=
    existsUnique_smooth_harmonic_filled_extension_of_paperKernelCoefficient_eq_zero
      order R r rho p geom hp hpInv g mu hconformal hmu data u hcoeff
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  have hwBoundary : EqOn w 0
      ((𝓡∂ 2).boundary (Filling (M := M) (J := J))) := by
    rw [boundary_filling_eq_image p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv]
    rintro _ ⟨q, hq, rfl⟩
    rw [hw.1 q]
    exact hu.2.2.2 q hq
  have hwIntrinsic : ∀ x : Filling (M := M) (J := J),
      (𝓡∂ 2).IsInteriorPoint x →
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w x = 0 := by
    intro x hx
    unfold intrinsicLaplacianOf
    exact hwHarm x hx
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 2)) :=
    ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  generalize hIdef :
    (𝓡∂ 2).transContinuousLinearEquiv e = I'
  have hI : I' = (𝓡∂ 2) := by
    exact hIdef.symm.trans (trans_refl_eq (𝓡∂ 2))
  letI : IsManifold I' ∞ (Filling (M := M) (J := J)) :=
    hI.symm ▸
      (inferInstance : IsManifold (𝓡∂ 2) ∞
        (Filling (M := M) (J := J)))
  let ghat' : ContMDiffRiemannianMetric I' 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace I' x) := by
    cases hI.symm
    exact metricAtOne ghat
  have hwIntrinsic' : ∀ x : Filling (M := M) (J := J),
      I'.IsInteriorPoint x → intrinsicLaplacianOf I' ghat' w x = 0 := by
    cases hI
    exact hwIntrinsic
  let C : CountableChartCover (M := Filling (M := M) (J := J))
      ((𝓡∂ 2).transContinuousLinearEquiv e) := by
    exact Classical.choice
      (exists_countableChartCover (M := Filling (M := M) (J := J))
        ((𝓡∂ 2).transContinuousLinearEquiv e))
  let ghatTrans : ContMDiffRiemannianMetric
      ((𝓡∂ 2).transContinuousLinearEquiv e) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦
        TangentSpace ((𝓡∂ 2).transContinuousLinearEquiv e) x) := by
    cases hIdef
    exact ghat'
  have hwIntrinsicTrans : ∀ x : Filling (M := M) (J := J),
      ((𝓡∂ 2).transContinuousLinearEquiv e).IsInteriorPoint x →
        intrinsicLaplacianOf ((𝓡∂ 2).transContinuousLinearEquiv e)
          ghatTrans w x = 0 := by
    cases hIdef
    exact hwIntrinsic'
  have hwZero : w = 0 :=
    global_eq_zero_of_boundary_of_interior_harmonic e C ghatTrans
      (by simpa using hwSmooth)
      (geom.everyComponentMeetsBoundary_filling hp hpInv hcomponent)
      hwBoundary hwIntrinsicTrans
  apply Subtype.ext
  funext q
  have hq := congrFun hwZero (ofOriginal q)
  rw [hw.1 q] at hq
  exact hq

/-- Once the geometric cutoff/Poisson construction supplies the packaged
corrected modes, the literal kernel has exactly the dimension claimed in the
paper. Zero-coefficient injectivity is discharged by the compactified Green
argument above. -/
theorem finrank_paperZeroBoundaryKernel_of_correctedModes
    [Nonempty M]
    (order : J → ℕ) (R r rho : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (hcomponent : ∀ q : M, ∃ b ∈ connectedComponent q,
      b ∈ (𝓡∂ 2).boundary M)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (D : ConformalGlobalCorrectedModes.Data order R p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2))) :
    Module.finrank ℝ
      (paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g)) =
        ∑ l, (2 * order l + 1) := by
  apply ConformalGlobalCorrectedModes.Data.finrank_zeroBoundaryKernel
    D geom.radius_pos
  intro u hcoeff
  exact eq_zero_of_kernelCoefficient_eq_zero
    order R r rho p geom hp hpInv hcomponent g mu hconformal hmu data
      u hcoeff

end SteklovLean.ConformalLiteralKernelUniqueness

section AxiomCheck

/-- info: 'SteklovLean.ConformalLiteralKernelUniqueness.eq_zero_of_kernelCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLiteralKernelUniqueness.eq_zero_of_kernelCoefficient_eq_zero

/-- info: 'SteklovLean.ConformalLiteralKernelUniqueness.finrank_paperZeroBoundaryKernel_of_correctedModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalLiteralKernelUniqueness.finrank_paperZeroBoundaryKernel_of_correctedModes

end AxiomCheck
