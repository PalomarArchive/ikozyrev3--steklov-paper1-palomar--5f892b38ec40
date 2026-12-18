module

public import SteklovLean.ConformalCutoffPrincipalFamily
public import SteklovLean.FinitePunctureFilledFunctionSmooth
public import SteklovLean.FinitePunctureOldChartHarmonicity
public import SteklovLean.FiniteDimensionalMemLpFamily

@[expose] public section

/-!
# The smooth compactified load of cutoff principal parts

The cutoff principal family is singular at the added punctures, but its
physical Laplacian is supported in the cutoff annuli.  This file constructs
the corresponding full-disk readings.  They are defined to be zero at the
centres and are proved smooth there from the literal cutoff geometry.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Bundle Filter InnerProductSpace Laplacian Manifold MeasureTheory Metric Set Topology
open scoped Bundle ContDiff Laplacian Manifold RealInnerProductSpace Topology

namespace SteklovLean.ConformalCutoffPrincipalLoad

open ConformalVariableOrderAsymptoticData
open ConformalCutoffPrincipalFamily
open ConformalGlobalAdmissibleSpace
open ConformalMetricPatching
open ConformalPaperF1
open ConformalPunctureCoordinateGerms
open ConformalSmoothHarmonicSpace
open FinitePunctureCutoffFamily
open FinitePunctureConformalHarmonicity
open FinitePunctureConformalMetricOverlap
open FinitePunctureGlobalMetric
open FinitePunctureFilledFunctionSmooth
open FinitePunctureGlobalConformalMultiplier
open FinitePunctureHalfSpaceCharts
open FinitePunctureOpenCharts
open FinitePunctureOldChartHarmonicity
open FinitePunctureSmoothTransitions
open FinitePunctureStandingGeometry
open FinitePunctureSupportCap
open FinitePunctureTopology
open FinitePunctureValueGluing
open HigherOrderPuncturePrincipalParts
open RiemannianCoordinateLaplacian

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taking the Euclidean Laplacian loses two derivatives and hence preserves
smoothness.  Mathlib supplies the smooth second derivative; this lemma records
the contraction with an orthonormal basis. -/
theorem contDiffAt_laplacian_top [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → F) {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (Δ f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  apply ContDiffAt.sum
  intro i _
  have hder : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 f) x :=
    hf.iteratedFDeriv_right (m := ∞) (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) F
    ![b i, b i]).contDiff.contDiffAt.comp x hder

variable {J : Type*} [Fintype J]

/-- The full-disk coordinate expression for the compactified-metric
Laplacian of a cutoff principal part.  The centre value is the forced smooth
value zero. -/
def cutoffLoadReading (order : J → ℕ) (μ : J → ℂ → ℝ)
    {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) (z : ℂ) : ℝ :=
  if z = 0 then 0 else
    (patchedCoefficient (data l).χ (μ l) z)⁻¹ *
      (Δ (fun w : ℂ ↦
        (data l).χ w * principalPart (order l) (c l) w)) z

/-- The load reading is identically zero on a neighbourhood of the filled
centre.  This is the analytic cancellation that removes the apparent pole. -/
theorem cutoffLoadReading_eventuallyEq_zero
    (order : J → ℕ) (μ : J → ℂ → ℝ) {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) :
    cutoffLoadReading order μ data c l =ᶠ[𝓝 0] 0 := by
  have hzeroClosed : (0 : ℂ) ∈ closedBall (0 : ℂ) (r l) := by
    simpa [mem_closedBall] using (data l).inner_radius_nonneg
  have hχ0 : (data l).χ =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 1) :=
    (data l).one_near_inner.filter_mono (nhds_le_nhdsSet hzeroClosed)
  rcases _root_.mem_nhds_iff.mp hχ0 with ⟨U, hUχ, hUopen, h0U⟩
  filter_upwards [hUopen.mem_nhds h0U] with z hzU
  by_cases hz0 : z = 0
  · simp [cutoffLoadReading, hz0]
  · have hproduct :
        (fun w : ℂ ↦ (data l).χ w * principalPart (order l) (c l) w)
          =ᶠ[𝓝 z] principalPart (order l) (c l) := by
      filter_upwards [hUopen.mem_nhds hzU] with w hwU
      rw [hUχ hwU, one_mul]
    have hlap :
        (Δ (fun w : ℂ ↦
          (data l).χ w * principalPart (order l) (c l) w)) z = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hproduct).self_of_nhds]
      exact (harmonicAt_principalPart (order l) (c l) hz0).2.self_of_nhds
    simp [cutoffLoadReading, hz0, hlap]

/-- Each coordinate load extends smoothly across the filled centre on the
whole article disk. -/
theorem contDiffOn_cutoffLoadReading
    (order : J → ℕ) (μ : J → ℂ → ℝ) {R r ρ : J → ℝ}
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) :
    ContDiffOn ℝ ∞ (cutoffLoadReading order μ data c l)
      (ball (0 : ℂ) (R l)) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst z
    have hconst : ContDiffAt ℝ ∞ (0 : ℂ → ℝ) 0 := contDiffAt_const
    exact (hconst.congr_of_eventuallyEq
      (cutoffLoadReading_eventuallyEq_zero order μ data c l)).contDiffWithinAt
  · have hprincipal : ContDiffAt ℝ ∞
        (principalPart (order l) (c l)) z :=
      contDiffAt_principalPart_top (order l) (c l) hz0
    have hproduct : ContDiffAt ℝ ∞
        (fun w : ℂ ↦ (data l).χ w * principalPart (order l) (c l) w) z :=
      (data l).contDiff_χ.contDiffAt.mul hprincipal
    have hlap : ContDiffAt ℝ ∞
        (Δ (fun w : ℂ ↦
          (data l).χ w * principalPart (order l) (c l) w)) z :=
      contDiffAt_laplacian_top Complex.orthonormalBasisOneI _ hproduct
    have hpatch : ContDiffAt ℝ ∞
        (patchedCoefficient (data l).χ (μ l)) z :=
      (data l).contDiffOn_patched.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hpatchPos : 0 < patchedCoefficient (data l).χ (μ l) z :=
      (data l).patched_pos z hz
    have hmul := (hpatch.inv hpatchPos.ne').mul hlap
    have heq : cutoffLoadReading order μ data c l =ᶠ[𝓝 z]
        (fun w ↦ (patchedCoefficient (data l).χ (μ l) w)⁻¹ *
          (Δ (fun y : ℂ ↦
            (data l).χ y * principalPart (order l) (c l) y)) w) := by
      filter_upwards [eventually_ne_nhds hz0] with w hw
      simp [cutoffLoadReading, hw]
    exact (hmul.congr_of_eventuallyEq heq).contDiffWithinAt

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- Away from the filled centre, the explicit coordinate load is the
compactified-metric Laplacian: by two-dimensional conformal covariance it is
the original intrinsic Laplacian multiplied by the inverse conformal factor. -/
theorem cutoffLoadReading_eq_intrinsicLaplacian
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R l) \ {0}) :
    cutoffLoadReading order μ data c l z =
      (conformalMultiplier (data l).χ (μ l) z)⁻¹ *
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
          (cutoffPrincipal order p data c) ((p l).symm z) := by
  let g1 := metricAtOne g
  letI : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 2) 1
      (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨g1.inner, g1.contMDiff, fun _ _ _ ↦ rfl⟩
  have hzTarget : z ∈ (p l).target := by simpa [geom.target_eq l] using hz
  have hqSource : (p l).symm z ∈ (p l).source :=
    (p l).symm.map_source hzTarget
  have hsmooth := contMDiff_cutoffPrincipal order p geom hp data c
  have hformula := laplacian_eq_inv_mul_flat (𝓡∂ 2)
    (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_metric (M := M) (𝓡∂ 2))
    (RiemannianLeviCivita.connection_torsion_eq_zero (M := M) (𝓡∂ 2))
    (p l) ((hp l).of_le (by simp)) ((hpInv l).of_le (by simp))
    (fun x ↦ μ l (p l x))
    (fun x hx ↦ (data l).mu_pos (by
      have htarget := (p l).map_source hx
      rw [geom.target_eq l] at htarget
      exact htarget))
    (fun x hx ↦ by
      intro v w
      have hμpos : 0 < μ l (p l x) := (data l).mu_pos (by
        have htarget := (p l).map_source hx
        rw [geom.target_eq l] at htarget
        exact htarget)
      change inner ℝ (mvfderiv (𝓡∂ 2) (p l) x v)
          (mvfderiv (𝓡∂ 2) (p l) x w) =
        (μ l (p l x))⁻¹ * g.inner x v w
      rw [hconformal l x hx v w]
      field_simp [hμpos.ne'])
    Complex.orthonormalBasisOneI (cutoffPrincipal order p data c)
    (hsmooth.contMDiffOn.of_le (by simp)) hqSource
  have hreading : chartReadings p (cutoffPrincipal order p data c) l
      =ᶠ[𝓝 z]
        (fun w : ℂ ↦ (data l).χ w * principalPart (order l) (c l) w) := by
    filter_upwards [(p l).open_target.mem_nhds hzTarget] with w hw
    apply chartReadings_cutoffPrincipal_eq_mul
      order p geom.target_eq geom.source_disjoint data c l
    simpa [geom.target_eq l] using hw
  have hlap := (InnerProductSpace.laplacian_congr_nhds hreading).self_of_nhds
  have hz0 : z ≠ 0 := by simpa using hz.2
  simp only [cutoffLoadReading, hz0, ↓reduceIte]
  rw [← hlap]
  have hright : p l ((p l).symm z) = z := (p l).right_inv hzTarget
  have hμpos : 0 < μ l z := (data l).mu_pos hz
  have hpatchPos : 0 < patchedCoefficient (data l).χ (μ l) z :=
    patchedCoefficient_pos ((data l).range_χ z).1
      ((data l).range_χ z).2 hμpos
  change (patchedCoefficient (data l).χ (μ l) z)⁻¹ *
      (Δ ((cutoffPrincipal order p data c) ∘ (p l).symm)) z =
    (conformalMultiplier (data l).χ (μ l) z)⁻¹ *
      CovariantHessian.laplacian (𝓡∂ 2)
        (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
        (cutoffPrincipal order p data c) ((p l).symm z)
  have hold : (μ l z)⁻¹ *
      (Δ ((cutoffPrincipal order p data c) ∘ (p l).symm)) z =
      CovariantHessian.laplacian (𝓡∂ 2)
        (RiemannianLeviCivita.connection (M := M) (𝓡∂ 2))
        (cutoffPrincipal order p data c) ((p l).symm z) := by
    simpa [hright] using hformula.symm
  rw [← hold]
  simp only [conformalMultiplier]
  field_simp [hμpos.ne', hpatchPos.ne']

/-- The Poisson load on the original locus, computed with the restriction of
the compactified metric.  In dimension two this is the original-metric
Laplacian multiplied by the inverse global conformal factor. -/
def cutoffLoad
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {μ : J → ℂ → ℝ} {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (q : M) : ℝ :=
  (globalConformalMultiplier p data q)⁻¹ *
    intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
      (cutoffPrincipal order p data c) q

/-- The corrected load is literally the intrinsic Laplacian of the cutoff
principal family for the metric induced from the conformal compactification.
This is the equation used in `lem:harmonic`, where the Poisson correction is
solved with the compactified metric. -/
theorem cutoffLoad_eq_intrinsicLaplacian_compactifiedRestriction
    [Nonempty M]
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
    (c : Coefficients J order) {q : M}
    (hq : (𝓡∂ 2).IsInteriorPoint q) :
    cutoffLoad g order p data c q =
      intrinsicLaplacianOf (𝓡∂ 2)
        (compactifiedRestrictionMetric p R geom hp hpInv g μ hconformal hμ
          r ρ data)
        (cutoffPrincipal order p data c) q := by
  rw [intrinsicLaplacian_compactifiedRestriction p R geom hp hpInv g μ
    hconformal hμ r ρ data (cutoffPrincipal order p data c)
    ((contMDiff_cutoffPrincipal order p geom
      (fun l ↦ (hp l).of_le (by simp)) data c).of_le (by simp)) hq]
  rfl

/-- The physical load is globally smooth on the original surface.  On an
end source this follows from its explicit smooth coordinate reading; off all
sources the closed total support cap gives a neighbourhood where the cutoff
principal family, and hence its Laplacian, is identically zero. -/
theorem contMDiff_cutoffLoad
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (cutoffLoad g order p data c) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  have hsmoothPrincipal := contMDiff_cutoffPrincipal order p geom hp data c
  have hclosed : IsClosed (totalSupportCap p R r ρ data) :=
    isClosed_totalSupportCap p R r ρ geom.radius_pos data inferInstance
  intro q
  by_cases hsource : ∃ l, q ∈ (p l).source
  · obtain ⟨l, hql⟩ := hsource
    have hzTarget : p l q ∈ (p l).target := (p l).map_source hql
    have hzBall : p l q ∈ ball (0 : ℂ) (R l) := by
      rw [geom.target_eq l] at hzTarget
      exact hzTarget.1
    have hreadAt : ContDiffAt ℝ ∞
        (cutoffLoadReading order μ data c l) (p l q) :=
      (contDiffOn_cutoffLoadReading order μ hμ data c l).contDiffAt
        (Metric.isOpen_ball.mem_nhds hzBall)
    have hpAt : ContMDiffAt (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
        (p l) q := (hp l).contMDiffAt ((p l).open_source.mem_nhds hql)
    have hcomp : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
        ((cutoffLoadReading order μ data c l) ∘ p l) q :=
      hreadAt.contMDiffAt.comp q hpAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(p l).open_source.mem_nhds hql] with y hy
    have hyTarget : p l y ∈ (p l).target := (p l).map_source hy
    have hyDisk : p l y ∈ ball (0 : ℂ) (R l) \ {0} := by
      simpa [geom.target_eq l] using hyTarget
    have hmult := globalConformalMultiplier_eq_on_end_source
      p R geom.target_eq geom.source_disjoint data l y hy
    have heq := (cutoffLoadReading_eq_intrinsicLaplacian
      order p geom hp hpInv g μ hconformal data c l hyDisk).symm
    rw [cutoffLoad, hmult]
    rw [(p l).left_inv hy] at heq
    exact heq
  · have hqNotCap : ofOriginal q ∉ totalSupportCap p R r ρ data := by
      intro hcap
      simp only [totalSupportCap, mem_iUnion] at hcap
      obtain ⟨l, hl⟩ := hcap
      have hactive := (ofOriginal_mem_range_filledSupportMap_iff
        p R r ρ geom.target_eq data l q).1 hl
      exact hsource ⟨l, hactive.1⟩
    let U : Set M :=
      (ofOriginal : M → Filling (M := M) (J := J)) ⁻¹'
        (totalSupportCap p R r ρ data)ᶜ
    have hUopen : IsOpen U := hclosed.isOpen_compl.preimage
      (continuous_ofOriginal p R geom.radius_pos)
    have hqU : q ∈ U := hqNotCap
    have hzeroOnU : ∀ y ∈ U, cutoffPrincipal order p data c y = 0 := by
      intro y hy
      change (∑ l, singleCutoffPrincipal order p data l (c l) y) = 0
      apply Finset.sum_eq_zero
      intro l _
      have hnotActive : ¬ IsActiveEnd p data y l := by
        intro hactive
        have hcap : ofOriginal y ∈ totalSupportCap p R r ρ data := by
          simp only [totalSupportCap, mem_iUnion]
          exact ⟨l, (ofOriginal_mem_range_filledSupportMap_iff
            p R r ρ geom.target_eq data l y).2 hactive⟩
        exact hy hcap
      by_cases hys : y ∈ (p l).source
      · have hnotSupport : p l y ∉ tsupport (data l).χ :=
          fun hs ↦ hnotActive ⟨hys, hs⟩
        simp [singleCutoffPrincipal, hys,
          image_eq_zero_of_notMem_tsupport hnotSupport]
      · simp [singleCutoffPrincipal, hys]
    have hloadZero : cutoffLoad g order p data c =ᶠ[𝓝 q] 0 := by
      filter_upwards [hUopen.mem_nhds hqU] with y hy
      have hprincipalZero : cutoffPrincipal order p data c =ᶠ[𝓝 y] 0 := by
        filter_upwards [hUopen.mem_nhds hy] with x hx
        exact hzeroOnU x hx
      change (globalConformalMultiplier p data y)⁻¹ *
          intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
            (cutoffPrincipal order p data c) y = 0
      rw [intrinsicLaplacianOf_congr_of_eventuallyEq (𝓡∂ 2)
        (metricAtOne g) (hsmoothPrincipal.of_le (by simp)) hprincipalZero]
      rw [intrinsicLaplacianOf_zero]
      simp
    have hconst : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (0 : M → ℝ) q :=
      contMDiffAt_const
    exact hconst.congr_of_eventuallyEq hloadZero

/-- The physical loads of the cutoff principal family depend linearly on all
varying-order coefficients. -/
def cutoffLoadLinear
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    {μ : J → ℂ → ℝ} {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    Coefficients J order →ₗ[ℝ] (M → ℝ) where
  toFun := cutoffLoad g order p data
  map_add' c d := by
    funext q
    change (globalConformalMultiplier p data q)⁻¹ *
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
          (cutoffPrincipal order p data (c + d)) q =
      (globalConformalMultiplier p data q)⁻¹ *
          intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
            (cutoffPrincipal order p data c) q +
        (globalConformalMultiplier p data q)⁻¹ *
          intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
            (cutoffPrincipal order p data d) q
    rw [map_add]
    rw [intrinsicLaplacianOf_add (𝓡∂ 2) (metricAtOne g)
      ((contMDiff_cutoffPrincipal order p geom hp data c).of_le (by simp))
      ((contMDiff_cutoffPrincipal order p geom hp data d).of_le (by simp)) q]
    ring
  map_smul' a c := by
    funext q
    change (globalConformalMultiplier p data q)⁻¹ *
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
          (cutoffPrincipal order p data (a • c)) q =
      a * ((globalConformalMultiplier p data q)⁻¹ *
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
          (cutoffPrincipal order p data c) q)
    rw [map_smul]
    rw [intrinsicLaplacianOf_smul (𝓡∂ 2) (metricAtOne g) a
      ((contMDiff_cutoffPrincipal order p geom hp data c).of_le (by simp)) q]
    ring

/-- Extend the physical load to every added puncture by its smooth
full-disk reading. -/
def filledCutoffLoad
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (μ : J → ℂ → ℝ) {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) : Filling (M := M) (J := J) → ℝ :=
  fillFunction (cutoffLoad g order p data c)
    (cutoffLoadReading order μ data c)

/-- The globally filled smooth load is a literal linear family.  At old
points this is linearity of the intrinsic Laplacian; at every added centre
all loads have the forced value zero. -/
def filledCutoffLoadLinear
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l)) :
    Coefficients J order →ₗ[ℝ] (Filling (M := M) (J := J) → ℝ) where
  toFun := filledCutoffLoad g order p μ data
  map_add' c d := by
    funext x
    cases x with
    | inl q =>
        exact congrFun (map_add (cutoffLoadLinear order p geom hp g data) c d) q
    | inr l =>
        change cutoffLoadReading order μ data (c + d) l 0 =
          cutoffLoadReading order μ data c l 0 +
            cutoffLoadReading order μ data d l 0
        simp [cutoffLoadReading]
  map_smul' a c := by
    funext x
    cases x with
    | inl q =>
        exact congrFun (map_smul (cutoffLoadLinear order p geom hp g data) a c) q
    | inr l =>
        change cutoffLoadReading order μ data (a • c) l 0 =
          a * cutoffLoadReading order μ data c l 0
        simp [cutoffLoadReading]

@[simp] theorem filledCutoffLoad_ofOriginal
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    (μ : J → ℂ → ℝ) {R r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (q : M) :
    filledCutoffLoad g order p μ data c (ofOriginal q) =
      cutoffLoad g order p data c q := rfl

/-- The compactified cutoff load vanishes on a whole neighbourhood of every
physical boundary point.  The finite support cap is closed and disjoint from
the boundary; on its open complement the cutoff principal is locally zero,
so its intrinsic Laplacian is zero as well. -/
theorem filledCutoffLoad_eventuallyEq_zero_at_boundary
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) {q : M}
    (hq : q ∈ (𝓡∂ 2).boundary M) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    filledCutoffLoad g order p μ data c =ᶠ[𝓝 (ofOriginal q)] 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : T2Space (Filling (M := M) (J := J)) := geom.t2Space_filling
  let K := totalSupportCap p R r ρ data
  have hKclosed : IsClosed K :=
    isClosed_totalSupportCap p R r ρ geom.radius_pos data inferInstance
  have hqK : ofOriginal q ∉ K := by
    intro hmem
    simp only [K, totalSupportCap, mem_iUnion] at hmem
    obtain ⟨l, hl⟩ := hmem
    have hactive := (ofOriginal_mem_range_filledSupportMap_iff
      p R r ρ geom.target_eq data l q).1 hl
    exact Set.disjoint_left.1 (geom.endSourcesAvoidBoundary l) hq hactive.1
  have hprincipalSmooth := contMDiff_cutoffPrincipal order p geom hp data c
  have hzeroOnComplement : ∀ x ∈ Kᶜ,
      filledCutoffLoad g order p μ data c x = 0 := by
    intro x hx
    rcases exists_eq_ofOriginal_of_notMem_totalSupportCap
      p R r ρ data x hx with ⟨y, rfl⟩
    rw [filledCutoffLoad_ofOriginal]
    have hyopen : ofOriginal y ∈ Kᶜ := hx
    have hprincipalZero : cutoffPrincipal order p data c =ᶠ[𝓝 y] 0 := by
      have hopen : IsOpen ((ofOriginal : M → Filling (M := M) (J := J)) ⁻¹' Kᶜ) :=
        hKclosed.isOpen_compl.preimage
          (continuous_ofOriginal p R geom.radius_pos)
      filter_upwards [hopen.mem_nhds hyopen] with z hz
      change (∑ l, singleCutoffPrincipal order p data l (c l) z) = 0
      apply Finset.sum_eq_zero
      intro l _
      have hnotActive : ¬ IsActiveEnd p data z l := by
        intro hactive
        apply hz
        apply mem_iUnion.2
        exact ⟨l, (ofOriginal_mem_range_filledSupportMap_iff
          p R r ρ geom.target_eq data l z).2 hactive⟩
      by_cases hzs : z ∈ (p l).source
      · have hnotSupport : p l z ∉ tsupport (data l).χ :=
          fun hs ↦ hnotActive ⟨hzs, hs⟩
        simp [singleCutoffPrincipal, hzs,
          image_eq_zero_of_notMem_tsupport hnotSupport]
      · simp [singleCutoffPrincipal, hzs]
    change (globalConformalMultiplier p data y)⁻¹ *
        intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne g)
          (cutoffPrincipal order p data c) y = 0
    rw [intrinsicLaplacianOf_congr_of_eventuallyEq (𝓡∂ 2)
      (metricAtOne g) (hprincipalSmooth.of_le (by simp)) hprincipalZero]
    rw [intrinsicLaplacianOf_zero]
    simp
  filter_upwards [hKclosed.isOpen_compl.mem_nhds hqK] with x hx
  exact hzeroOnComplement x hx

/-- Near every old interior point, the filled cutoff load is the Laplacian
of one globally `C²` filled representative of the cutoff principal germ.
The representative is local to the chosen point; no false smooth extension
of the singular principal part across the added punctures is used. -/
theorem exists_filled_cutoffPrincipal_laplacian_eventuallyEq
    [Nonempty M]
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
    (c : Coefficients J order) (q : M)
    (hq : (𝓡∂ 2).IsInteriorPoint q) :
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
    let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
    ∃ w : Filling (M := M) (J := J) → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 w ∧
      (fun y : M ↦ w (ofOriginal y)) =ᶠ[𝓝 q]
        cutoffPrincipal order p data c ∧
      filledCutoffLoad g order p μ data c =ᶠ[𝓝 (ofOriginal q)]
        (fun x ↦ intrinsicLaplacianOf (𝓡∂ 2) (metricAtOne ghat) w x) := by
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
  let principal := cutoffPrincipal order p data c
  have hprincipal : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 principal :=
    (contMDiff_cutoffPrincipal order p geom
      (fun l ↦ (hp l).of_le (by simp)) data c).of_le (by simp)
  obtain ⟨w, hw, hwOld⟩ :=
    exists_filled_contMDiff_two_eventuallyEq_of_original
      p R geom hp hpInv principal hprincipal q
  refine ⟨w, hw, hwOld, ?_⟩
  rcases mem_nhds_iff.mp hwOld with ⟨V, hVeq, hVopen, hqV⟩
  let Vint : Set M := V ∩ (𝓡∂ 2).interior M
  have hVintOpen : IsOpen Vint := hVopen.inter
    (ModelWithCorners.isOpen_interior (I := (𝓡∂ 2))
      (n := (∞ : WithTop ℕ∞)) (by simp))
  have hqVint : q ∈ Vint := ⟨hqV, hq⟩
  have hImageOpen : IsOpen
      (ofOriginal '' Vint : Set (Filling (M := M) (J := J))) :=
    isOpenMap_ofOriginal p R geom.radius_pos geom.target_eq Vint hVintOpen
  filter_upwards [hImageOpen.mem_nhds ⟨q, hqVint, rfl⟩] with y hy
  obtain ⟨z, hzVint, rfl⟩ := hy
  have hwOldAt : (fun y : M ↦ w (ofOriginal y)) =ᶠ[𝓝 z] principal := by
    filter_upwards [hVopen.mem_nhds hzVint.1] with y hyV
    exact hVeq hyV
  have htransport := intrinsicLaplacianOf_ofOriginal_of_eventuallyEq
    p R geom hp hpInv g μ hconformal hμ r ρ data w principal hw z
      hwOldAt hzVint.2
  have hload := cutoffLoad_eq_intrinsicLaplacian_compactifiedRestriction
    order p R r ρ geom hp hpInv g μ hconformal hμ data c hzVint.2
  exact hload.trans htransport.symm

/-- The declared full-disk readings are the literal readings of the filled
load, including at the newly added centre. -/
theorem filledCutoffLoad_filledChartInverse
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (R l)) :
    filledCutoffLoad g order p μ data c (filledChartInverse p l z) =
      cutoffLoadReading order μ data c l z := by
  apply fillFunction_filledChartInverse p R
  · intro k w hw hw0
    have hwTarget : w ∈ (p k).target := by
      rw [geom.target_eq k]
      exact ⟨hw, by simpa using hw0⟩
    have hqSource : (p k).symm w ∈ (p k).source :=
      (p k).symm.map_source hwTarget
    have hmult := globalConformalMultiplier_eq_on_end_source
      p R geom.target_eq geom.source_disjoint data k ((p k).symm w) hqSource
    have heq := cutoffLoadReading_eq_intrinsicLaplacian
      order p geom hp hpInv g μ hconformal data c k ⟨hw, by simpa using hw0⟩
    rw [cutoffLoad, hmult, (p k).right_inv hwTarget]
    exact heq
  · exact hz

/-- The compactified Poisson load vanishes on an actual neighbourhood of
each added puncture.  This is stronger than merely assigning value zero at
the new point: it transports the full-disk zero germ through the filled
chart. -/
theorem filledCutoffLoad_eventuallyEq_zero_at_puncture
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    filledCutoffLoad g order p μ data c =ᶠ[𝓝 (puncture l)] 0 := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  let e := filledChart p R geom.radius_pos geom.target_eq
    geom.source_disjoint l
  have hzero : cutoffLoadReading order μ data c l =ᶠ[𝓝 0] 0 :=
    cutoffLoadReading_eventuallyEq_zero order μ data c l
  have h0target : (0 : ℂ) ∈ e.target := by
    rw [show e.target = ball (0 : ℂ) (R l) by
      exact filledChart_target p R geom.radius_pos geom.target_eq
        geom.source_disjoint l]
    simpa [mem_ball] using geom.radius_pos l
  have hpunctureSource : puncture l ∈ e.source := by
    have hs := e.symm.map_source h0target
    simpa [e, filledChart_symm_zero p R geom.radius_pos geom.target_eq
      geom.source_disjoint l] using hs
  have he0 : e (puncture l) = 0 := by
    exact filledChart_puncture p R geom.radius_pos geom.target_eq
      geom.source_disjoint l
  have heTendsto : Tendsto e (𝓝 (puncture l)) (𝓝 0) := by
    rw [← he0]
    exact e.continuousOn.continuousAt (e.open_source.mem_nhds hpunctureSource)
  have hchartZero :
      (cutoffLoadReading order μ data c l ∘ e) =ᶠ[𝓝 (puncture l)] 0 :=
    hzero.comp_tendsto heTendsto
  filter_upwards [hchartZero, e.open_source.mem_nhds hpunctureSource] with x hxzero hxsource
  have hxTarget : e x ∈ e.target := e.map_source hxsource
  have hxBall : e x ∈ ball (0 : ℂ) (R l) := by
    simpa [e, filledChart_target] using hxTarget
  have hread := filledCutoffLoad_filledChartInverse order p geom hp hpInv
    g μ hconformal data c l hxBall
  rw [← filledChart_symm_apply p R geom.radius_pos geom.target_eq
    geom.source_disjoint l hxBall, e.left_inv hxsource] at hread
  exact hread.trans hxzero

/-- The physical cutoff load has now been promoted to an actual globally
smooth scalar on the finite conformal compactification. -/
theorem contMDiff_filledCutoffLoad
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    {r ρ : J → ℝ}
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) :=
      fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2)
        (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
        geom.source_disjoint
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (filledCutoffLoad g order p μ data c) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) :=
    fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2)
      (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R geom.radius_pos geom.target_eq
      geom.source_disjoint
  apply contMDiff_of_old_and_smooth_filledReadings
    p R geom.radius_pos geom.target_eq geom.source_disjoint hp hpInv
    (cutoffLoad g order p data c)
    (cutoffLoadReading order μ data c)
    (filledCutoffLoad g order p μ data c)
  · exact contMDiff_cutoffLoad order p geom
      (fun l ↦ (hp l).of_le (by simp))
      (fun l ↦ (hpInv l).of_le (by simp))
      g μ hconformal hμ data c
  · exact contDiffOn_cutoffLoadReading order μ hμ data c
  · intro q
    rfl
  · intro l z hz
    exact filledCutoffLoad_filledChartInverse order p geom
      (fun k ↦ (hp k).of_le (by simp))
      (fun k ↦ (hpInv k).of_le (by simp))
      g μ hconformal data c l hz

/-- The smooth filled cutoff load belongs to the physical `L²` space of the
compactified metric.  This is the exact load integrability needed by the
compact Poisson solver; compactness makes the support condition automatic. -/
theorem memLp_filledCutoffLoad
    [Nonempty M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
    (data : ∀ l, EndPatchData (μ l) (R l) (r l) (ρ l))
    (c : Coefficients J order) :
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
    let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
    let ghat1 := metricAtOne ghat
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    MemLp (filledCutoffLoad g order p μ data c) 2
      (Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b) := by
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
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ghat1 := metricAtOne ghat
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  letI : IsFiniteMeasureOnCompacts
      (Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b) :=
    isFiniteMeasureOnCompacts_riemannianMeasure
      (M := Filling (M := M) (J := J)) (𝓡∂ 2) b.addHaar b
  apply (contMDiff_filledCutoffLoad order p geom hp hpInv g μ hconformal
    hμ data c).continuous.memLp_of_hasCompactSupport
  exact HasCompactSupport.intro isCompact_univ (by simp)

/-- The whole finite family of filled cutoff loads is a continuous linear
map into the physical `L²` space of the compactification.  Thus the canonical
energy solution operator can be composed with it without making unrelated
choices for individual coefficient vectors. -/
theorem exists_filledCutoffLoad_toLp_continuousLinear
    [Nonempty M]
    (order : J → ℕ) (p : J → OpenPartialHomeomorph M ℂ)
    {R : J → ℝ} (geom : StandingEndGeometry p R)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) ∞
      (p l) (p l).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) ∞
      (p l).symm (p l).target)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : M ↦ TangentSpace (𝓡∂ 2) q))
    (μ : J → ℂ → ℝ) (hconformal : IsConformalPunctureMetric p g μ)
    (hμ : ∀ l, ContDiffOn ℝ ∞ (μ l) (ball (0 : ℂ) (R l) \ {0}))
    (r ρ : J → ℝ)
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
    let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
    let ghat1 := metricAtOne ghat
    letI : RiemannianBundle
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
      ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let dA := Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b
    ∃ L : Coefficients J order →L[ℝ]
        Lp ℝ 2 dA,
      ∀ c, L c =
        (memLp_filledCutoffLoad order p geom hp hpInv g μ hconformal
          hμ r ρ data c).toLp
            (filledCutoffLoad g order p μ data c) := by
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
  let ghat := geom.compactifiedMetric hp hpInv g μ hconformal hμ r ρ data
  let ghat1 := metricAtOne ghat
  letI : RiemannianBundle
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : Filling (M := M) (J := J) ↦ TangentSpace (𝓡∂ 2) x) :=
    ⟨ghat1.inner, ghat1.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let dA : Measure (Filling (M := M) (J := J)) :=
    Pointwise.riemannianMeasure (𝓡∂ 2) b.addHaar b
  let loads := filledCutoffLoadLinear order p geom
    (fun l ↦ (hp l).of_le (by simp)) g μ data
  let hloads : ∀ c, MemLp (loads c) 2 dA := fun c ↦
    memLp_filledCutoffLoad order p geom hp hpInv g μ hconformal
      hμ r ρ data c
  refine ⟨FiniteDimensionalMemLpFamily.toLpContinuousLinear dA loads hloads, ?_⟩
  intro c
  rfl

end SteklovLean.ConformalCutoffPrincipalLoad

section AxiomCheck

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.contDiffAt_laplacian_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.contDiffAt_laplacian_top

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.contDiffOn_cutoffLoadReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.contDiffOn_cutoffLoadReading

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoadReading_eq_intrinsicLaplacian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoadReading_eq_intrinsicLaplacian

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoad_eq_intrinsicLaplacian_compactifiedRestriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoad_eq_intrinsicLaplacian_compactifiedRestriction

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.exists_filled_cutoffPrincipal_laplacian_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.exists_filled_cutoffPrincipal_laplacian_eventuallyEq

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_filledChartInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_filledChartInverse

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_eventuallyEq_zero_at_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_eventuallyEq_zero_at_puncture

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_eventuallyEq_zero_at_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoad_eventuallyEq_zero_at_boundary

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.contMDiff_cutoffLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.contMDiff_cutoffLoad

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.contMDiff_filledCutoffLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.contMDiff_filledCutoffLoad

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoadLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.cutoffLoadLinear

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoadLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.filledCutoffLoadLinear

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.memLp_filledCutoffLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.memLp_filledCutoffLoad

/-- info: 'SteklovLean.ConformalCutoffPrincipalLoad.exists_filledCutoffLoad_toLp_continuousLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SteklovLean.ConformalCutoffPrincipalLoad.exists_filledCutoffLoad_toLp_continuousLinear

end AxiomCheck
