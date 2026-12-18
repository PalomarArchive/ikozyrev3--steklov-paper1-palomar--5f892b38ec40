module

public import SteklovLean.ConformalPaperF1
public import SteklovLean.ConformalSmoothHarmonicSpace
public import SteklovLean.ConformalLiteralKernelFilledExtension
public import SteklovLean.FinitePunctureCutoffFamily
public import SteklovLean.FinitePunctureConformalHarmonicity
public import SteklovLean.FinitePunctureConformalMetricOverlap
public import SteklovLean.FinitePunctureFilledFunctionSmooth
public import SteklovLean.FinitePunctureOldChartHarmonicity

@[expose] public section

/-!
# Flat harmonicity of the genuine puncture readings

The literal harmonic space of the conformal paper uses the intrinsic
Levi--Civita Laplacian of the physical metric. Its asymptotic data are the
functions u composed with p_l inverse on punctured complex disks. The
standing conformal metric identity and positivity already contained in
EndPatchData turn intrinsic harmonicity into ordinary flat harmonicity.
-/

noncomputable section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Bundle Filter InnerProductSpace Manifold Metric Set Topology
open scoped Bundle ContDiff Laplacian Manifold RealInnerProductSpace

namespace SteklovLean.ConformalPunctureReadingHarmonicity

open ConformalGlobalAdmissibleSpace
open ConformalLiteralKernelFilledExtension
open ConformalPaperF1
open ConformalSmoothHarmonicSpace
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureCutoffFamily
open FinitePunctureFilledFunctionSmooth
open FinitePunctureOldChartHarmonicity
open FinitePunctureStandingGeometry
open RiemannianCoordinateLaplacian

abbrev Model2 := EuclideanSpace ℝ (Fin 2)

variable {M J : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype J]

/-- Rewrite the metric convention in the inverse-factor form consumed by
the coordinate Laplacian theorem. -/
theorem coordinate_inner_eq_inv_mul_metric
    (p : J → OpenPartialHomeomorph M ℂ)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (l : J) {q : M} (hq : q ∈ (p l).source) (hmu : 0 < mu l (p l q))
    (v w : TangentSpace (𝓡∂ 2) q) :
    inner ℝ (mvfderiv (𝓡∂ 2) (p l) q v)
        (mvfderiv (𝓡∂ 2) (p l) q w) =
      (mu l (p l q))⁻¹ * g.inner q v w := by
  rw [hconformal l q hq v w]
  field_simp [hmu.ne']

/-- A globally smooth scalar which is intrinsically harmonic for the
physical metric has flat-harmonic readings on all actual punctured disks.
No coordinate harmonicity premise is carried by the theorem. -/
theorem harmonicOnNhd_chartReadings_of_intrinsic
    (R r rho : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (u : M → ℝ) (huSmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (huHarmonic : ∀ q, intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g) u q = 0) :
    ∀ l, HarmonicOnNhd (chartReadings p u l)
      (ball (0 : ℂ) (R l) \ {0}) := by
  let g1 := metricAtOne g
  letI : RiemannianBundle (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q) :=
    ⟨g1.inner, g1.contMDiff, fun _ _ _ ↦ rfl⟩
  intro l
  have hread : ContDiffOn ℝ ∞ (chartReadings p u l) (p l).target := by
    exact (huSmooth.contMDiffOn.comp (hpInv l)
      (fun z hz ↦ (p l).map_target hz)).contDiffOn
  intro z hz
  have hzTarget : z ∈ (p l).target := by simpa [htarget l] using hz
  refine ⟨(hread.contDiffAt ((p l).open_target.mem_nhds hzTarget)).of_le (by simp), ?_⟩
  filter_upwards [(p l).open_target.mem_nhds hzTarget] with y hy
  have hq : (p l).symm y ∈ (p l).source := (p l).map_target hy
  have hintrinsic : CovariantHessian.laplacian (𝓡∂ 2)
      (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2)) u
      ((p l).symm y) = 0 := by
    simpa [g1, intrinsicLaplacianOf] using huHarmonic ((p l).symm y)
  have hflat := (laplacian_eq_zero_iff_flat (𝓡∂ 2)
    (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_metric (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) (𝓡∂ 2))
    (p l) ((hp l).of_le (by simp)) ((hpInv l).of_le (by simp))
    (fun q ↦ mu l (p l q))
    (fun q hq' ↦ (data l).mu_pos (by
      have htarget' := (p l).map_source hq'
      rw [htarget l] at htarget'
      exact htarget'))
    (fun q hq' ↦ by
      intro v w
      change _ = _ * g.inner q v w
      exact coordinate_inner_eq_inv_mul_metric p g mu hconformal l hq'
        ((data l).mu_pos (by
          have htarget' := (p l).map_source hq'
          rw [htarget l] at htarget'
          exact htarget')) v w)
    Complex.orthonormalBasisOneI u (huSmooth.contMDiffOn.of_le (by simp)) hq).mp
      hintrinsic
  change (Δ (u ∘ (p l).symm)) y = 0
  simpa only [(p l).right_inv hy] using hflat

/-- For the literal kernel of the paper, zero canonical principal data now
produce the simultaneous filled representative directly from the geometric
premises. Flat harmonicity of the puncture readings is derived internally by
`harmonicOnNhd_chartReadings_of_intrinsic`. -/
theorem existsUnique_filled_extension_of_paperKernelCoefficient_eq_zero
    (order : J → ℕ) (R r rho : J → ℝ) (hR : ∀ l, 0 < R l)
    (p : J → OpenPartialHomeomorph M ℂ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g))
    (hcoeff : kernelCoefficientMap order R hR p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2)) u = 0) :
    ∃ (bound : J → ℝ) (v : J → ℂ → ℝ),
      (∀ l, 0 < bound l) ∧
      (∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn
          (v l) (chartReadings p u.1 l)) ∧
      (∀ l, Set.InjOn
        (FinitePunctureValueGluing.filledChartInverse p l)
        (ball (0 : ℂ) (R l))) ∧
      ∃! w : FinitePunctureValueGluing.Filling (M := M) (J := J) → ℝ,
        (∀ q, w (FinitePunctureValueGluing.ofOriginal q) = u.1 q) ∧
        ∀ l z, z ∈ ball (0 : ℂ) (R l) →
          w (FinitePunctureValueGluing.filledChartInverse p l z) = v l z := by
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  have hharm := harmonicOnNhd_chartReadings_of_intrinsic R r rho p htarget
    hp hpInv g mu hconformal data u.1 hu.1 hu.2.1
  exact existsUnique_filled_extension_of_kernelCoefficient_eq_zero
    order R hR p htarget
    (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
    (boundaryRestriction (𝓡∂ 2)) u hcoeff hharm

/-- Geometric strengthening of the literal-kernel endpoint: the unique
filled representative is globally smooth on the actual compactification.
The only remaining analytic property needed by the Green endpoint is its
intrinsic harmonicity for the patched compactified metric. -/
theorem existsUnique_smooth_filled_extension_of_paperKernelCoefficient_eq_zero
    (order : J → ℕ) (R r rho : J → ℝ) (hR : ∀ l, 0 < R l)
    (p : J → OpenPartialHomeomorph M ℂ)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g))
    (hcoeff : kernelCoefficientMap order R hR p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2)) u = 0) :
    letI : TopologicalSpace
        (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
      FinitePunctureTopology.fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
      FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
        p R hR htarget hdisjoint
    ∃ (bound : J → ℝ) (v : J → ℂ → ℝ)
        (w : FinitePunctureValueGluing.Filling (M := M) (J := J) → ℝ),
      (∀ l, 0 < bound l) ∧
      (∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn
          (v l) (chartReadings p u.1 l)) ∧
      (∀ l, Set.InjOn
        (FinitePunctureValueGluing.filledChartInverse p l)
        (ball (0 : ℂ) (R l))) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w ∧
      ((∀ q, w (FinitePunctureValueGluing.ofOriginal q) = u.1 q) ∧
        ∀ l z, z ∈ ball (0 : ℂ) (R l) →
          w (FinitePunctureValueGluing.filledChartInverse p l z) = v l z) ∧
      ∀ w' : FinitePunctureValueGluing.Filling (M := M) (J := J) → ℝ,
        ((∀ q, w' (FinitePunctureValueGluing.ofOriginal q) = u.1 q) ∧
          ∀ l z, z ∈ ball (0 : ℂ) (R l) →
            w' (FinitePunctureValueGluing.filledChartInverse p l z) = v l z) →
        w' = w := by
  letI : TopologicalSpace
      (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
    FinitePunctureTopology.fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
    FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
      p R hR htarget hdisjoint
  obtain ⟨bound, v, hbound, hv, hinj, w, hw, hwuniq⟩ :=
    existsUnique_filled_extension_of_paperKernelCoefficient_eq_zero
      order R r rho hR p htarget
      (fun l ↦ (hp l).of_le (by simp))
      (fun l ↦ (hpInv l).of_le (by simp))
      g mu hconformal data u hcoeff
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  have hwSmooth := contMDiff_of_old_and_harmonic_filledReadings
    p R hR htarget hdisjoint hp hpInv u.1 v w hu.1
      (fun l ↦ (hv l).1) hw.1 hw.2
  exact ⟨bound, v, w, hbound, hv, hinj, hwSmooth, hw, hwuniq⟩

/-- Final geometric strengthening: the filled representative of a literal
kernel element with zero principal vector is smooth and harmonic for the
actual patched compactified metric on the whole interior. -/
theorem existsUnique_smooth_harmonic_filled_extension_of_paperKernelCoefficient_eq_zero
    [Nonempty M]
    (order : J → ℕ) (R r rho : J → ℝ)
    (p : J → OpenPartialHomeomorph M ℂ)
    (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ Model2
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (mu : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g mu)
    (hmu : ∀ l, ContDiffOn ℝ ∞ (mu l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (mu l) (R l) (r l) (rho l))
    (u : paperZeroBoundaryKernel (𝓡∂ 2) order R p (metricAtOne g))
    (hcoeff : kernelCoefficientMap order R geom.radius_pos p
      (smoothHarmonicSubmodule (𝓡∂ 2) (metricAtOne g))
      (boundaryRestriction (𝓡∂ 2)) u = 0) :
    letI : TopologicalSpace
        (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
      FinitePunctureTopology.fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
      FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
        p R geom.radius_pos geom.target_eq geom.source_disjoint
    ∃ (bound : J → ℝ) (v : J → ℂ → ℝ)
        (w : FinitePunctureValueGluing.Filling (M := M) (J := J) → ℝ),
      (∀ l, 0 < bound l) ∧
      (∀ l, HarmonicOnNhd (v l) (ball (0 : ℂ) (R l)) ∧
        (ball (0 : ℂ) (R l) \ {0}).EqOn
          (v l) (chartReadings p u.1 l)) ∧
      (∀ l, Set.InjOn
        (FinitePunctureValueGluing.filledChartInverse p l)
        (ball (0 : ℂ) (R l))) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w ∧
      ((∀ q, w (FinitePunctureValueGluing.ofOriginal q) = u.1 q) ∧
        ∀ l z, z ∈ ball (0 : ℂ) (R l) →
          w (FinitePunctureValueGluing.filledChartInverse p l z) = v l z) ∧
      (∀ x,
        (𝓡∂ 2).IsInteriorPoint x →
        letI : T2Space
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
          geom.t2Space_filling
        letI : IsManifold (𝓡∂ 2) ∞
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
          FinitePunctureSmoothTransitions.halfSpaceFillingIsManifold_of_smoothPunctureCharts
            p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
        letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
          (𝓡∂ 2).secondCountableTopology
        letI : CompactSpace
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
          geom.compactSpace_filling
        letI : SecondCountableTopology
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
          ChartedSpace.secondCountable_of_sigmaCompact
            (EuclideanHalfSpace 2)
            (FinitePunctureValueGluing.Filling (M := M) (J := J))
        letI : MeasurableSpace
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
          borel (FinitePunctureValueGluing.Filling (M := M) (J := J))
        letI : BorelSpace
            (FinitePunctureValueGluing.Filling (M := M) (J := J)) := ⟨rfl⟩
        let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu
          r rho data
        letI : RiemannianBundle
            (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) y) :=
          ⟨ghat.toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle Model2
            (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) y) :=
          ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
        letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
            (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
              TangentSpace (𝓡∂ 2) y) :=
          ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
        CovariantHessian.laplacian (𝓡∂ 2)
          (RiemannianLeviCivita.connection
            (M := FinitePunctureValueGluing.Filling (M := M) (J := J))
            (𝓡∂ 2)) w x = 0) ∧
      ∀ w' : FinitePunctureValueGluing.Filling (M := M) (J := J) → ℝ,
        ((∀ q, w' (FinitePunctureValueGluing.ofOriginal q) = u.1 q) ∧
          ∀ l z, z ∈ ball (0 : ℂ) (R l) →
            w' (FinitePunctureValueGluing.filledChartInverse p l z) = v l z) →
        w' = w := by
  letI : TopologicalSpace
      (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
    FinitePunctureTopology.fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
    FinitePunctureHalfSpaceCharts.halfSpaceFillingChartedSpace
      p R geom.radius_pos geom.target_eq geom.source_disjoint
  obtain ⟨bound, v, w, hbound, hv, hinj, hwSmooth, hw, hwuniq⟩ :=
    existsUnique_smooth_filled_extension_of_paperKernelCoefficient_eq_zero
      order R r rho geom.radius_pos p geom.target_eq geom.source_disjoint
        hp hpInv g mu hconformal data u hcoeff
  have hu := (mem_paperZeroBoundaryKernel_iff
    (𝓡∂ 2) order R p (metricAtOne g) u.1).mp u.property
  have hwHarm : ∀ x,
      (𝓡∂ 2).IsInteriorPoint x →
      letI : T2Space
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
        geom.t2Space_filling
      letI : IsManifold (𝓡∂ 2) ∞
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
        FinitePunctureSmoothTransitions.halfSpaceFillingIsManifold_of_smoothPunctureCharts
          p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
      letI : SecondCountableTopology (EuclideanHalfSpace 2) :=
        (𝓡∂ 2).secondCountableTopology
      letI : CompactSpace
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
        geom.compactSpace_filling
      letI : SecondCountableTopology
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
        ChartedSpace.secondCountable_of_sigmaCompact
          (EuclideanHalfSpace 2)
          (FinitePunctureValueGluing.Filling (M := M) (J := J))
      letI : MeasurableSpace
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) :=
        borel (FinitePunctureValueGluing.Filling (M := M) (J := J))
      letI : BorelSpace
          (FinitePunctureValueGluing.Filling (M := M) (J := J)) := ⟨rfl⟩
      let ghat := geom.compactifiedMetric hp hpInv g mu hconformal hmu
        r rho data
      letI : RiemannianBundle
          (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
            TangentSpace (𝓡∂ 2) y) :=
        ⟨ghat.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle Model2
          (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
            TangentSpace (𝓡∂ 2) y) :=
        ⟨ghat.inner, ghat.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
      letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1 Model2
          (fun y : FinitePunctureValueGluing.Filling (M := M) (J := J) ↦
            TangentSpace (𝓡∂ 2) y) :=
        ⟨ghat.inner, ghat.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
      CovariantHessian.laplacian (𝓡∂ 2)
        (RiemannianLeviCivita.connection
          (M := FinitePunctureValueGluing.Filling (M := M) (J := J))
          (𝓡∂ 2)) w x = 0 := by
    intro x hx
    exact intrinsicLaplacian_eq_zero p R geom hp hpInv g mu hconformal
      hmu r rho data w u.1 hwSmooth (hu.1.of_le (by simp)) hw.1
        (fun q _ ↦ hu.2.1 q) v (fun l ↦ (hv l).1) hw.2 x hx
  exact ⟨bound, v, w, hbound, hv, hinj, hwSmooth, hw, hwHarm, hwuniq⟩

end SteklovLean.ConformalPunctureReadingHarmonicity

section AxiomCheck

/-- info: 'SteklovLean.ConformalPunctureReadingHarmonicity.harmonicOnNhd_chartReadings_of_intrinsic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureReadingHarmonicity.harmonicOnNhd_chartReadings_of_intrinsic

/-- info: 'SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_filled_extension_of_paperKernelCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_filled_extension_of_paperKernelCoefficient_eq_zero

/-- info: 'SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_smooth_filled_extension_of_paperKernelCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_smooth_filled_extension_of_paperKernelCoefficient_eq_zero

/-- info: 'SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_smooth_harmonic_filled_extension_of_paperKernelCoefficient_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalPunctureReadingHarmonicity.existsUnique_smooth_harmonic_filled_extension_of_paperKernelCoefficient_eq_zero

end AxiomCheck
