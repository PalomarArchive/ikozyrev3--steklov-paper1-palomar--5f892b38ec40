module

public import SteklovLean.ConformalPaperF1
public import SteklovLean.FinitePunctureFilledFunctionSmooth
public import SteklovLean.FinitePunctureConformalHarmonicity
public import SteklovLean.FinitePunctureStandingGeometry

@[expose] public section

/-!
# Harmonicity in the actual filled end charts

The compactified metric is a positive scalar multiple of the flat pullback
metric throughout every filled end chart. Thus a smooth filled function whose
chart reading is flat harmonic has zero intrinsic Laplacian there.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Bundle Filter InnerProductSpace Manifold Metric Set Topology
open scoped Bundle ContDiff Laplacian Manifold RealInnerProductSpace

namespace SteklovLean.FinitePunctureFilledChartHarmonicity

open ConformalPaperF1
open ConformalMetricPatching
open FinitePunctureValueGluing
open FinitePunctureTopology
open FinitePunctureOpenCharts
open FinitePunctureHalfSpaceCharts
open FinitePunctureSmoothTransitions
open FinitePunctureFilledComplexSmooth
open FinitePunctureConformalFlatMetric
open FinitePuncturePatchedMetric
open FinitePunctureCutoffFamily
open FinitePunctureConformalMetricOverlap
open FinitePunctureGlobalMetric
open FinitePunctureGlobalMetricSmooth
open FinitePunctureConformalHarmonicity
open FinitePunctureStandingGeometry
open RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- The intrinsic Laplacian of a smooth filled function vanishes at every
point of a filled end chart when its full-disk reading is flat harmonic. -/
theorem intrinsicLaplacian_eq_zero_on_filledChart
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (r rho : J → ℝ)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (w : Filling (M := M) (J := J) → ℝ)
    (hwSmooth :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      letI : ChartedSpace (EuclideanHalfSpace 2)
          (Filling (M := M) (J := J)) :=
        halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
          geom.source_disjoint
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w)
    (v : J → ℂ → ℝ)
    (hv : ∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)))
    (hwRead : ∀ l z, z ∈ ball (0 : ℂ) (R l) →
      w (filledChartInverse p l z) = v l z)
    (l : J)
    (x : Filling (M := M) (J := J))
    (hx :
      letI : TopologicalSpace (Filling (M := M) (J := J)) :=
        fillingTopology p R
      x ∈ (filledChart p R geom.radius_pos geom.target_eq
        geom.source_disjoint l).source) :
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
    letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
      (𝓡∂ 2).secondCountableTopology
    letI : CompactSpace (Filling (M := M) (J := J)) :=
      geom.compactSpace_filling
    letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
      ChartedSpace.secondCountable_of_sigmaCompact
        (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
    letI : MeasurableSpace (Filling (M := M) (J := J)) :=
      borel (Filling (M := M) (J := J))
    letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
    let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
    letI : RiemannianBundle
        (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨ghat.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle Model2
        (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
        (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
      ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
    CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection
        (M := Filling (M := M) (J := J)) (𝓡∂ 2)) w x = 0 := by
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
  letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).secondCountableTopology
  letI : CompactSpace (Filling (M := M) (J := J)) :=
    geom.compactSpace_filling
  letI : SecondCountableTopology (Filling (M := M) (J := J)) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (EuclideanHalfSpace 2) (Filling (M := M) (J := J))
  letI : MeasurableSpace (Filling (M := M) (J := J)) :=
    borel (Filling (M := M) (J := J))
  letI : BorelSpace (Filling (M := M) (J := J)) := ⟨rfl⟩
  let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu r rho data
  letI : RiemannianBundle
      (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨ghat.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  let e := filledChart p R geom.radius_pos geom.target_eq
    geom.source_disjoint l
  have hxHalf : x ∈ (halfSpaceFilledChart p R geom.radius_pos
      geom.target_eq geom.source_disjoint l).source := by
    rwa [halfSpaceFilledChart_source]
  have hcoordEq : complexFilledChartMap p R geom.radius_pos geom.target_eq
      geom.source_disjoint l =ᶠ[𝓝 x] e := by
    apply Filter.eventuallyEq_of_mem
      ((halfSpaceFilledChart p R geom.radius_pos geom.target_eq
        geom.source_disjoint l).open_source.mem_nhds hxHalf)
    intro y hy
    exact complexFilledChartMap_eq_filledChart p R geom.radius_pos
      geom.target_eq geom.source_disjoint l hy
  have hderiv :
      mvfderiv (𝓡∂ 2)
          (complexFilledChartMap p R geom.radius_pos geom.target_eq
            geom.source_disjoint l) x =
        mvfderiv (𝓡∂ 2) e x := by
    unfold mvfderiv
    rw [hcoordEq.mfderiv_eq, hcoordEq.self_of_nhds]
    rfl
  have hpos (q : Filling (M := M) (J := J)) (hq : q ∈ e.source) :
      0 < patchedCoefficient (data l).χ (mu l) (e q) := by
    have hqHalf : q ∈ (halfSpaceFilledChart p R geom.radius_pos
        geom.target_eq geom.source_disjoint l).source := by
      rwa [halfSpaceFilledChart_source]
    have heq := complexFilledChartMap_eq_filledChart p R geom.radius_pos
      geom.target_eq geom.source_disjoint l hqHalf
    rw [← heq]
    exact (data l).patched_pos _
      (complexFilledChartMap_mem_ball p R geom.radius_pos geom.target_eq
        geom.source_disjoint l hqHalf)
  have hmetric (q : Filling (M := M) (J := J)) (hq : q ∈ e.source)
      (a b : TangentSpace (𝓡∂ 2) q) :
      inner ℝ (mvfderiv (𝓡∂ 2) e q a) (mvfderiv (𝓡∂ 2) e q b) =
        (patchedCoefficient (data l).χ (mu l) (e q))⁻¹ *
          inner ℝ a b := by
    have hqHalf : q ∈ (halfSpaceFilledChart p R geom.radius_pos
        geom.target_eq geom.source_disjoint l).source := by
      rwa [halfSpaceFilledChart_source]
    have heqN : complexFilledChartMap p R geom.radius_pos geom.target_eq
        geom.source_disjoint l =ᶠ[𝓝 q] e := by
      apply Filter.eventuallyEq_of_mem
        ((halfSpaceFilledChart p R geom.radius_pos geom.target_eq
          geom.source_disjoint l).open_source.mem_nhds hqHalf)
      intro y hy
      exact complexFilledChartMap_eq_filledChart p R geom.radius_pos
        geom.target_eq geom.source_disjoint l hy
    have hD : mvfderiv (𝓡∂ 2)
          (complexFilledChartMap p R geom.radius_pos geom.target_eq
            geom.source_disjoint l) q =
        mvfderiv (𝓡∂ 2) e q := by
      unfold mvfderiv
      rw [heqN.mfderiv_eq, heqN.self_of_nhds]
      rfl
    change _ = _ * ghat.inner q a b
    change _ = _ * globalPatchedInner p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv g mu r rho data q a b
    rw [globalPatchedInner_eq_local_on_filledChart p R geom.radius_pos
      geom.target_eq geom.source_disjoint hp hpInv g mu hconformal r rho
      data l q hqHalf, patchedFilledChartInner_apply,
      conformalFlatFilledChartInner_apply, hD, heqN.self_of_nhds]
    have hpq := hpos q hq
    field_simp [hpq.ne']
  change CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection
        (M := Filling (M := M) (J := J)) (𝓡∂ 2)) w x = 0
  apply (laplacian_eq_zero_iff_flat (𝓡∂ 2)
    (RiemannianLeviCivita.connection
      (M := Filling (M := M) (J := J)) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_metric
      (M := Filling (M := M) (J := J)) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_torsion_eq_zero
      (M := Filling (M := M) (J := J)) (𝓡∂ 2))
    e
    ((contMDiffOn_filledChart p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv l).of_le (by simp))
    ((contMDiffOn_filledChart_symm p R geom.radius_pos geom.target_eq
      geom.source_disjoint hp hpInv l).of_le (by simp))
    (fun q ↦ patchedCoefficient (data l).χ (mu l) (e q))
    hpos hmetric Complex.orthonormalBasisOneI w
    (hwSmooth.contMDiffOn.of_le (by simp)) hx).2
  have hxTarget : e x ∈ e.target := e.map_source hx
  have hxBall : e x ∈ ball (0 : ℂ) (R l) := by
    rwa [filledChart_target] at hxTarget
  have hreading : (w ∘ e.symm) =ᶠ[𝓝 (e x)] v l := by
    apply Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hxTarget)
    intro z hz
    have hzBall : z ∈ ball (0 : ℂ) (R l) := by
      rwa [filledChart_target] at hz
    change w ((filledChart p R geom.radius_pos geom.target_eq
      geom.source_disjoint l).symm z) = v l z
    rw [filledChart_symm_apply p R geom.radius_pos geom.target_eq
      geom.source_disjoint l hzBall]
    exact hwRead l z hzBall
  exact (laplacian_congr_nhds hreading).eq_of_nhds.trans
    ((hv l (e x) hxBall).2.self_of_nhds)

end SteklovLean.FinitePunctureFilledChartHarmonicity

section AxiomCheck

/-- info: 'SteklovLean.FinitePunctureFilledChartHarmonicity.intrinsicLaplacian_eq_zero_on_filledChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.FinitePunctureFilledChartHarmonicity.intrinsicLaplacian_eq_zero_on_filledChart

end AxiomCheck
